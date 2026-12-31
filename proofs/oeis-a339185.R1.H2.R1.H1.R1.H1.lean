import OMAReductions.R_oeis_a339185_R1_H2_R1_H1_R1

-- Step oeis-a339185.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a339185.R1.H2.R1.H1.R1
-- Witnesses from OEIS A339185 for n in 15..32, certified via Pocklington primality
-- certificates and explicit composite divisors.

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
  powModAux 55 (a % m) e m 1

private theorem powMod_eq {a e m : ℕ} (he : e < 2 ^ 55) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq 55 (a % m) e m 1 he, one_mul, ← Nat.pow_mod]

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
    decide (2 ≤ p) && decide (p - 1 < 2 ^ 55) &&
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
    (hr : r.Prime) (hrp : r ∣ p) (hlt : (p - 1) / q < 2 ^ 55)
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
    {p a r : ℕ} (hr : r.Prime) (hrp : r ∣ p) (hp55 : p - 1 < 2 ^ 55)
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
    have hdiv_lt : (p - 1) / q < 2 ^ 55 := lt_of_le_of_lt (Nat.div_le_self _ _) hp55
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
    exact checkFactors_spec hcheck hr hrp hp55 hdvd_ord rest q (acc * q ^ e) F hcf hFdvd hacc' hbound'

private theorem checkPCert_spec : ∀ fuel p c, checkPCert fuel p c = true → p.Prime
  | 0, _, _, h => by simp [checkPCert] at h
  | fuel + 1, p, .small, h => checkSmallPrime_spec h
  | fuel + 1, p, .pock a fs, h => by
    simp only [checkPCert, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hp2, hp55⟩, hpow⟩, hmatch⟩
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
        have hm := powMod_eq hp55 (a := a) (m := p)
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
        checkFactors_spec (checkPCert_spec fuel) hr hrp hp55 hdvd_ord fs 0 1 F hcf hFdvd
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
    if checkPCert 10 x c then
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
      have h1 := count_sum_two_prime hx3 hxodd (checkPCert_spec 10 x c hpr)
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_15 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 15).primeFactorsList.length = 15 :=
  checkBlock_spec (p := 9742969) (n := 15) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 11])
    (es := [
    .pr (.pock 2 [(135319, 1, 9045630, (.pock 2 [(1187, 1, 49090, .small)]))]), .skip 4, .comp 881,
    .skip 3, .comp 569, .skip 7, .pr (.pock 2 [(4457, 1, 1833097, .small)]), .skip 2, .comp 1709,
    .pr (.pock 2 [(17093, 1, 4271831, (.pock 2 [(4273, 1, 14814, .small)]))]), .skip 2,
    .pr (.pock 2 [(405959, 1, 2359820, (.pock 2 [(107, 1, 95988, .small), (271, 1, 33243, .small)]))]),
    .skip 7, .comp 349, .skip 2,
    .pr (.pock 2 [(58693, 1, 7234210, (.pock 2 [(67, 1, 29758, .small), (73, 1, 27832, .small)]))]),
    .skip 3, .comp 617, .skip 1, .comp 4999, .skip 12,
    .pr (.pock 2 [(23, 1, 4478769, .small), (41, 2, 1751499, .small)]), .skip 1,
    .pr (.pock 2 [(243577, 1, 7296526, (.pock 2 [(17, 1, 46937, .small), (199, 1, 18300, .small)]))]),
    .skip 2, .pr (.pock 2 [(113, 1, 2167001, .small), (2269, 1, 8603531, .small)]),
    .pr (.pock 2 [(202981, 1, 9533409, (.pock 2 [(17, 1, 90744, .small), (199, 1, 73612, .small)]))]),
    .skip 1, .comp 223, .skip 9, .comp 281, .skip 2,
    .pr (.pock 2 [(21089, 1, 1785301, (.pock 2 [(659, 1, 10712, .small)]))]), .skip 5,
    .pr (.pock 2 [(3733, 1, 536171, .small)]), .skip 2, .comp 383, .skip 1,
    .pr (.pock 2 [(67, 1, 2776478, .small), (661, 1, 5444000, .small)]), .skip 9,
    .pr (.pock 2 [(7, 2, 9406780, .small), (1657, 1, 7076488, .small)]), .skip 4,
    .pr (.pock 2 [(974317, 1, 4666817, (.pock 2 [(1657, 1, 837889, .small)]))]), .skip 2,
    .comp 1291,
    .pr (.pock 2 [(1623863, 1, 1701190, (.pock 2 [(811931, 1, 541288, (.pock 2 [(1657, 1, 1978, .small)]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_16 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 16).primeFactorsList.length = 16 :=
  checkBlock_spec (p := 188017) (n := 16) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 7])
    (es := [
    .pr (.pock 2 [(3917, 1, 91026, .small)]), .skip 1,
    .pr (.pock 2 [(17, 1, 177388, .small), (79, 1, 5868, .small)]), .skip 3,
    .pr (.pock 2 [(1741, 1, 46323, .small)]), .skip 11, .comp 491, .skip 19, .comp 239, .skip 6,
    .pr (.pock 2 [(107, 1, 29038, .small), (293, 1, 153576, .small)]), .skip 2, .comp 313, .skip 8,
    .comp 419, .skip 2, .pr (.pock 2 [(3, 3, 176020, .small), (67, 1, 88557, .small)]), .skip 2,
    .pr (.pock 2 [(31357, 1, 14932, (.pock 2 [(13, 1, 17573, .small), (67, 1, 26787, .small)]))]),
    .skip 1, .pr (.pock 2 [(89, 1, 163678, .small), (151, 1, 87893, .small)]), .skip 5,
    .pr (.pock 2 [(94079, 1, 62720, (.pock 2 [(2767, 1, 86174, .small)]))]), .skip 5,
    .pr (.pock 2 [(607, 1, 123167, .small)]), .skip 3,
    .pr (.pock 2 [(79, 1, 73706, .small), (397, 1, 68889, .small)]), .skip 1, .comp 227, .skip 2,
    .pr (.pock 2 [(13, 1, 61690, .small), (47, 1, 67353, .small)]), .comp 307, .skip 2,
    .pr (.pock 2 [(15683, 1, 92467, (.pock 2 [(7841, 1, 5228, (.pock 6 [(2, 5, 3920, .small), (7, 2, 2055, .small)]))]))]),
    .skip 25, .pr (.pock 2 [(23531, 1, 89326, (.pock 2 [(181, 1, 10892, .small)]))]), .skip 5,
    .pr (.pock 2 [(9413, 1, 437, (.pock 2 [(181, 1, 6316, .small)]))]), .skip 5,
    .pr (.pock 2 [(41, 2, 183836, .small)]), .skip 3, .pr (.pock 2 [(523, 1, 54985, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_17 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 17).primeFactorsList.length = 17 :=
  checkBlock_spec (p := 382355863) (n := 17) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 151])
    (es := [
    .pr (.pock 2 [(35423, 1, 248000371, (.pock 2 [(199, 1, 13208, .small)]))]), .skip 8, .comp 2557,
    .skip 5, .comp 15607, .skip 2, .comp 241, .skip 8, .comp 293, .skip 4, .comp 6967,
    .pr (.pock 2 [(143527, 1, 357479030, (.pock 2 [(1259, 1, 14849, .small)]))]), .skip 8,
    .comp 773, .skip 17, .comp 5107, .skip 2, .comp 421, .skip 4, .comp 1867, .comp 2593, .skip 4,
    .pr (.pock 2 [(77557, 1, 142186644, (.pock 2 [(281, 1, 31273, .small)]))]), .skip 9,
    .pr (.pock 2 [(1820743, 1, 3080734, (.pock 3 [(7, 2, 683463, .small), (563, 1, 390852, .small)]))]),
    .skip 4, .comp 14639, .skip 5, .comp 1103, .skip 2, .comp 1097, .skip 3,
    .pr (.pock 2 [(563947, 1, 4412176, (.pock 2 [(193, 1, 461931, .small), (487, 1, 442905, .small)]))]),
    .skip 7,
    .pr (.pock 2 [(191178041, 1, 127452028, (.pock 6 [(2, 3, 95589020, .small), (5, 1, 167993375, .small), (787, 1, 77827737, .small)]))]),
    .skip 2, .comp 1381, .skip 5, .comp 1429, .comp 1409, .skip 11, .comp 13441, .skip 1,
    .pr (.pock 2 [(2941201, 1, 197535121, (.pock 3 [(5, 2, 3503, .small), (19, 1, 2365451, .small), (43, 1, 2215174, .small)]))]),
    .skip 2, .pr (.pock 2 [(713351, 1, 335120242, (.pock 2 [(1297, 1, 189592, .small)]))]), .skip 9,
    .comp 9007, .skip 7, .pr (.pock 2 [(179, 1, 62582065, .small), (1129, 1, 188558674, .small)]),
    .skip 3, .comp 359, .skip 8, .comp 727, .skip 5,
    .pr (.pock 2 [(43499, 1, 304658747, (.pock 2 [(239, 1, 15482, .small)]))]), .skip 2, .comp 1669,
    .skip 2, .comp 2659, .skip 7,
    .pr (.pock 2 [(66083, 1, 181003278, (.pock 2 [(37, 1, 23691, .small), (47, 1, 20265, .small)]))]),
    .pr (.pock 2 [(227593, 1, 290070716, (.pock 2 [(29, 1, 104271, .small), (109, 1, 167615, .small)]))]),
    .skip 4, .pr (.pock 2 [(5, 5, 30666052, .small), (467, 1, 369623017, .small)]),
    .pr (.pock 2 [(10621007, 1, 359408558, (.pock 2 [(482773, 1, 474001, (.pock 2 [(40231, 1, 354623, (.pock 2 [(3, 3, 12481, .small), (149, 1, 18777, .small)]))]))]))]),
    .skip 2, .comp 4283, .skip 4, .comp 389, .skip 3, .comp 449, .skip 1, .comp 3593, .skip 12,
    .comp 401, .skip 2, .comp 1019, .skip 2, .comp 593, .skip 10, .comp 5741, .comp 631, .skip 17,
    .comp 26699, .skip 1, .comp 563, .skip 2, .comp 1627,
    .pr (.pock 2 [(980401, 1, 49887710, (.pock 2 [(5, 2, 444694, .small), (43, 1, 777205, .small)]))]),
    .skip 2, .comp 853, .skip 10, .comp 281, .skip 3,
    .pr (.pock 2 [(63726071, 1, 66760646, (.pock 2 [(2063, 1, 57404259, .small), (3089, 1, 9967027, .small)]))]),
    .skip 1, .comp 20047, .pr (.pock 2 [(31991, 1, 223311526, (.pock 2 [(457, 1, 18696, .small)]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_18 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 18).primeFactorsList.length = 18 :=
  checkBlock_spec (p := 236527) (n := 18) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 13])
    (es := [
    .pr (.pock 2 [(499, 1, 164208, .small)]), .skip 10, .pr (.pock 2 [(4549, 1, 108299, .small)]),
    .skip 3, .comp 1033, .skip 2, .pr (.pock 2 [(89, 1, 176000, .small), (443, 1, 98019, .small)]),
    .skip 4, .pr (.pock 2 [(7, 2, 182162, .small), (71, 1, 234501, .small)]), .skip 3, .comp 659,
    .skip 10, .comp 223, .skip 2, .pr (.pock 2 [(3697, 1, 35787, .small)]), .skip 8,
    .pr (.pock 2 [(19, 1, 207294, .small), (479, 1, 12573, .small)]), .skip 6,
    .pr (.pock 7 [(2, 5, 118320, .small), (29, 1, 66159, .small)]), .skip 5,
    .pr (.pock 2 [(37, 1, 144066, .small), (41, 1, 167274, .small)]), .skip 2,
    .pr (.pock 2 [(39443, 1, 7513, (.pock 2 [(37, 1, 29391, .small), (41, 1, 24332, .small)]))]),
    .skip 5, .comp 311, .skip 4, .pr (.pock 2 [(61, 1, 75443, .small), (97, 1, 94562, .small)]),
    .skip 8, .pr (.pock 2 [(29, 1, 67542, .small), (53, 1, 9356, .small)]),
    .pr (.pock 2 [(5, 2, 19831, .small), (263, 1, 150096, .small)]), .skip 2,
    .pr (.pock 2 [(39451, 1, 221678, (.pock 2 [(263, 1, 37864, .small)]))]), .skip 2,
    .pr (.pock 2 [(1409, 1, 169325, .small)]), .skip 4,
    .pr (.pock 2 [(118361, 1, 78908, (.pock 2 [(11, 1, 57311, .small), (269, 1, 63006, .small)]))]),
    .skip 2, .pr (.pock 2 [(127, 1, 28282, .small), (233, 1, 228425, .small)]), .skip 3,
    .pr (.pock 5 [(2, 6, 118368, .small), (137, 1, 124732, .small)]), .skip 5,
    .pr (.pock 2 [(109, 1, 155069, .small), (181, 1, 55562, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_19 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 19).primeFactorsList.length = 19 :=
  checkBlock_spec (p := 3198295691) (n := 19) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 11, 11])
    (es := [
    .pr (.pock 2 [(494327, 1, 3103346284, (.pock 2 [(31, 1, 371701, .small), (67, 1, 107290, .small)]))]),
    .pr (.pock 2 [(240763, 1, 665487550, (.pock 2 [(40127, 1, 42038, (.pock 2 [(20063, 1, 13376, (.pock 2 [(1433, 1, 2437, .small)]))]))]))]),
    .skip 4, .comp 233, .skip 6,
    .pr (.pock 2 [(419, 1, 2662420584, .small), (751, 1, 1004674229, .small)]), .skip 1, .comp 2659,
    .skip 3,
    .pr (.pock 7 [(2, 4, 1599147864, .small), (3, 2, 2803914495, .small), (23, 1, 2791928948, .small), (149, 1, 2033241842, .small)]),
    .skip 4,
    .pr (.pock 2 [(524827, 1, 2445693197, (.pock 2 [(9719, 1, 453360, (.pock 3 [(113, 1, 7000, .small)]))]))]),
    .comp 4447, .skip 2, .comp 607, .skip 4, .comp 883, .skip 11, .comp 641, .skip 2,
    .pr (.pock 2 [(2, 1, 1599147893, .small), (7, 1, 2166490990, .small), (67, 2, 1951757767, .small)]),
    .skip 6, .pr (.pock 2 [(211, 1, 1479122067, .small), (401, 1, 2428114106, .small)]), .skip 4,
    .pr (.pock 2 [(389561, 1, 2170776961, (.pock 2 [(9739, 1, 2739, (.pock 2 [(541, 1, 5639, .small)]))]))]),
    .comp 7789, .skip 7,
    .pr (.pock 2 [(8786527, 1, 141542892, (.pock 2 [(209203, 1, 3302198, (.pock 2 [(17, 1, 34372, .small), (293, 1, 68388, .small)]))]))]),
    .pr (.pock 2 [(106609861, 1, 805490480, (.pock 2 [(211, 1, 67956849, .small), (401, 1, 96200977, .small)]))]),
    .skip 7,
    .pr (.pock 2 [(1599147923, 1, 1066098616, (.pock 2 [(25579, 1, 169995773, (.pock 2 [(7, 2, 17428, .small), (29, 1, 9792, .small)])), (31259, 1, 716557792, (.pock 2 [(15629, 1, 10420, (.pock 2 [(3907, 1, 1042, .small)]))]))]))]),
    .skip 11, .pr (.pock 2 [(1399, 1, 1976434876, .small), (2969, 1, 979449408, .small)]), .skip 3,
    .comp 2039, .skip 13,
    .pr (.pock 2 [(123011381, 1, 1694153082, (.pock 2 [(100829, 1, 27864527, (.pock 2 [(13, 1, 92895, .small), (277, 1, 9685, .small)]))]))]),
    .pr (.pock 2 [(29613851, 1, 2072881808, (.pock 2 [(211, 1, 5482687, .small), (401, 1, 21961772, .small)]))]),
    .skip 1, .comp 7057, .skip 3, .comp 22037, .skip 2,
    .pr (.pock 2 [(25383301, 1, 2351776202, (.pock 2 [(211, 1, 20980934, .small), (401, 1, 18140278, .small)]))]),
    .skip 4,
    .pr (.pock 3 [(2, 7, 1599147968, .small), (11, 1, 1008891604, .small), (233, 1, 2562248732, .small)]),
    .comp 14627, .skip 4, .comp 79621, .skip 3, .comp 1091, .skip 4, .comp 10067, .skip 12,
    .comp 49789, .skip 2, .comp 5449, .skip 14,
    .pr (.pock 2 [(2, 2, 1599148014, .small), (97, 1, 1374100653, .small), (349, 1, 1502705830, .small)]),
    .skip 4,
    .pr (.pock 2 [(13687, 1, 537049398, (.pock 2 [(2281, 1, 12818, .small)])), (16691, 1, 2668363901, (.pock 2 [(1669, 1, 310, .small)]))]),
    .comp 487, .skip 2, .comp 1117, .skip 1,
    .pr (.pock 2 [(653, 1, 3183156097, .small), (4259, 1, 846001460, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_20 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 20).primeFactorsList.length = 20 :=
  checkBlock_spec (p := 1843111) (n := 20) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5])
    (es := [
    .pr (.pock 2 [(20479, 1, 1540954, (.pock 2 [(3413, 1, 15278, .small)]))]), .skip 2,
    .pr (.pock 2 [(13963, 1, 1779777, (.pock 2 [(179, 1, 102, .small)]))]), .skip 5,
    .pr (.pock 2 [(3, 3, 750143, .small), (53, 1, 1374778, .small)]), .skip 4,
    .pr (.pock 2 [(199, 1, 1770282, .small), (421, 1, 902391, .small)]),
    .pr (.pock 2 [(17, 1, 1719005, .small), (139, 1, 1305920, .small)]), .skip 2,
    .pr (.pock 2 [(102397, 1, 132817, (.pock 2 [(23, 1, 56599, .small), (53, 1, 60710, .small)]))]),
    .skip 5, .pr (.pock 2 [(277, 1, 1708958, .small), (1109, 1, 869143, .small)]), .skip 4,
    .pr (.pock 2 [(239, 1, 1012507, .small), (241, 1, 252167, .small)]), .skip 6,
    .pr (.pock 2 [(29, 1, 1758206, .small), (107, 1, 878385, .small)]), .skip 1, .comp 541,
    .pr (.pock 2 [(269, 1, 1097693, .small), (571, 1, 1810056, .small)]), .skip 5,
    .pr (.pock 7 [(2, 13, 921600, .small)]), .skip 2,
    .pr (.pock 2 [(307201, 1, 1726178, (.pock 7 [(2, 12, 153600, .small)]))]), .skip 2,
    .pr (.pock 2 [(21943, 1, 205203, (.pock 2 [(23, 1, 8537, .small), (53, 1, 16860, .small)]))]),
    .skip 1, .pr (.pock 2 [(115201, 1, 1368371, (.pock 13 [(2, 9, 57600, .small)]))]), .skip 2,
    .comp 659, .skip 8, .pr (.pock 2 [(29, 1, 1445117, .small), (227, 1, 708038, .small)]), .skip 3,
    .comp 467, .skip 1, .pr (.pock 2 [(460813, 1, 1597486, (.pock 2 [(3491, 1, 143988, .small)]))]),
    .skip 6, .comp 3067, .skip 1, .comp 397,
    .pr (.pock 2 [(25601, 1, 440504, (.pock 3 [(2, 10, 12800, .small)]))]), .skip 1,
    .pr (.pock 2 [(27107, 1, 1219321, (.pock 2 [(13553, 1, 9036, (.pock 3 [(11, 2, 7638, .small)]))]))]),
    .skip 9, .comp 311, .skip 7, .pr (.pock 2 [(5009, 1, 982999, .small)]), .skip 3,
    .pr (.pock 2 [(15361, 1, 621871, (.pock 7 [(2, 10, 7680, .small)]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_21 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 21).primeFactorsList.length = 21 :=
  checkBlock_spec (p := 21640201361) (n := 21) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 23])
    (es := [
    .pr (.pock 3 [(2, 4, 10820100680, .small), (23, 1, 18421868160, .small), (29, 1, 21401035910, .small), (67, 1, 14117158375, .small)]),
    .skip 2, .comp 13873, .comp 683, .skip 4,
    .pr (.pock 2 [(77842451, 1, 15138515666, (.pock 2 [(2, 1, 38921225, .small), (5, 2, 6040155, .small), (7, 1, 49201185, .small), (37, 1, 59811851, .small)]))]),
    .comp 53113, .skip 5, .comp 557, .skip 1, .comp 36541, .skip 5,
    .pr (.pock 2 [(2841413, 1, 21072035925, (.pock 2 [(7, 3, 2617954, .small), (109, 1, 1554272, .small)]))]),
    .skip 3, .comp 26339, .skip 1, .comp 25969, .comp 1931, .skip 7,
    .pr (.pock 2 [(255173, 1, 10697697850, (.pock 2 [(63793, 1, 221150, (.pock 2 [(443, 1, 44314, .small)]))]))]),
    .comp 2239, .skip 10, .comp 937, .skip 8,
    .pr (.pock 2 [(541005037, 1, 10138810509, (.pock 2 [(28661, 1, 498587357, (.pock 2 [(1433, 1, 16815, .small)]))]))]),
    .comp 306827, .skip 2, .comp 1733, .skip 5,
    .pr (.pock 2 [(335507, 1, 9912944932, (.pock 2 [(739, 1, 335149, .small)]))]), .skip 4,
    .comp 353, .skip 3, .comp 15803, .skip 1,
    .pr (.pock 2 [(11579, 1, 17864960832, (.pock 2 [(827, 1, 2297, .small)])), (15319, 1, 3916941729, (.pock 2 [(23, 1, 8207, .small), (37, 1, 8177, .small)]))]),
    .skip 2, .comp 21893, .skip 3, .comp 25951, .skip 4,
    .pr (.pock 2 [(10820100773, 1, 7213400516, (.pock 2 [(23, 1, 9468962317, .small), (37, 1, 7713536845, .small), (757, 1, 9691237474, .small)]))]),
    .pr (.pock 2 [(2, 2, 10820100774, .small), (7, 1, 6609205484, .small), (89, 1, 4504198850, .small), (149, 1, 7145079574, .small)]),
    .skip 1,
    .pr (.pock 2 [(1352512597, 1, 19029244451, (.pock 2 [(47819, 1, 1070997746, (.pock 2 [(23909, 1, 15940, (.pock 2 [(43, 1, 16245, .small), (139, 1, 21643, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(4418171, 1, 10882759954, (.pock 2 [(11941, 1, 2243707, (.pock 2 [(199, 1, 118, .small)]))]))]),
    .skip 5, .comp 16267, .comp 701, .skip 1, .comp 12157, .comp 8429, .skip 5, .comp 1433, .skip 7,
    .comp 1039, .skip 5, .comp 402541, .skip 5, .comp 10433, .comp 7027, .skip 11,
    .pr (.pock 5 [(2, 3, 10820100828, .small), (139, 1, 6191565620, .small), (383, 1, 4944040619, .small)]),
    .skip 5, .comp 51343, .skip 1,
    .pr (.pock 2 [(62907563, 1, 1081996619, (.pock 2 [(443011, 1, 41333975, (.pock 2 [(14767, 1, 71346, (.pock 2 [(23, 1, 10166, .small), (107, 1, 4444, .small)]))]))]))]),
    .skip 8, .comp 7019, .skip 3,
    .pr (.pock 2 [(2125339, 1, 10911059454, (.pock 2 [(15401, 1, 1420058, (.pock 2 [(5, 2, 7536, .small), (11, 1, 1046, .small)]))]))]),
    .skip 8, .pr (.pock 2 [(811, 1, 3489790995, .small), (4021, 1, 1236563822, .small)]), .skip 1,
    .comp 19841, .skip 2,
    .pr (.pock 2 [(11, 1, 7107013137, .small), (13, 1, 4332594983, .small), (83, 1, 4661688263, .small), (89, 1, 21538834082, .small)]),
    .skip 2,
    .pr (.pock 2 [(50561219, 1, 11364293740, (.pock 2 [(24473, 1, 21113003, (.pock 2 [(19, 1, 20916, .small), (23, 1, 2375, .small)]))]))]),
    .skip 3, .comp 569, .skip 2,
    .pr (.pock 2 [(3606700291, 1, 7900391114, (.pock 2 [(120223343, 1, 1145601278, (.pock 2 [(449, 1, 31002857, .small), (1613, 1, 102479619, .small)]))]))]),
    .skip 4, .comp 41177, .skip 2, .comp 6121, .skip 2, .comp 167911,
    .pr (.pock 2 [(3, 1, 21399057584, .small), (5, 1, 2707502533, .small), (11, 1, 13747238121, .small), (2269, 1, 21237017845, .small)]),
    .skip 2, .comp 40853, .skip 2,
    .pr (.pock 2 [(4002997, 1, 4885932539, (.pock 2 [(97, 1, 688639, .small), (181, 1, 651303, .small)]))]),
    .skip 1, .comp 1049,
    .pr (.pock 2 [(1803350149, 1, 14326394884, (.pock 2 [(150279179, 1, 1742137531, (.pock 2 [(1533461, 1, 6309121, (.pock 2 [(76673, 1, 1518594, (.pock 2 [(599, 1, 74500, .small)]))]))]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_22 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 22).primeFactorsList.length = 22 :=
  checkBlock_spec (p := 7600499) (n := 22) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7])
    (es := [
    .pr (.pock 2 [(59, 1, 5325594, .small), (1571, 1, 3241071, .small)]), .comp 839, .skip 2,
    .comp 461, .skip 4, .pr (.pock 2 [(24677, 1, 2146802, (.pock 2 [(199, 1, 9501, .small)]))]),
    .skip 5, .comp 311, .skip 6,
    .pr (.pock 2 [(1266757, 1, 6032177, (.pock 2 [(105563, 1, 524954, (.pock 2 [(1123, 1, 33745, .small)]))]))]),
    .skip 8, .pr (.pock 2 [(2879, 1, 3215447, .small)]), .skip 5,
    .pr (.pock 2 [(30161, 1, 3154307, (.pock 3 [(2, 4, 15080, .small), (29, 1, 14863, .small)]))]),
    .skip 4, .comp 1259, .skip 3, .comp 1637, .skip 2,
    .pr (.pock 2 [(633383, 1, 1646332, (.pock 2 [(316691, 1, 211128, (.pock 2 [(2879, 1, 250259, .small)]))]))]),
    .skip 1, .pr (.pock 2 [(61, 1, 1004449, .small), (89, 1, 5202240, .small)]), .skip 3, .comp 487,
    .skip 1,
    .pr (.pock 2 [(1900153, 1, 6587198, (.pock 3 [(3, 3, 623433, .small), (463, 1, 201939, .small)]))]),
    .skip 8, .pr (.pock 2 [(760063, 1, 586950, (.pock 2 [(967, 1, 317658, .small)]))]),
    .pr (.pock 2 [(17, 1, 766324, .small), (1433, 1, 5860520, .small)]), .skip 4, .comp 1453,
    .skip 6, .comp 1471, .skip 4,
    .pr (.pock 2 [(223549, 1, 3209863, (.pock 2 [(1433, 1, 218470, .small)]))]), .skip 12,
    .comp 233, .skip 7, .comp 317, .comp 599, .skip 4, .comp 1019, .skip 2,
    .pr (.pock 2 [(97, 1, 2081155, .small), (193, 1, 5480709, .small)]),
    .pr (.pock 2 [(316697, 1, 881589, (.pock 2 [(1277, 1, 294616, .small)]))]), .skip 4, .comp 229,
    .skip 6, .comp 331, .skip 1,
    .pr (.pock 2 [(1900189, 1, 3547020, (.pock 2 [(52783, 1, 953158, (.pock 2 [(463, 1, 47503, .small)]))]))]),
    .comp 523, .skip 5, .pr (.pock 2 [(28151, 1, 2585164, (.pock 2 [(563, 1, 26486, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(316699, 1, 7587275, (.pock 2 [(52783, 1, 160863, (.pock 2 [(463, 1, 47503, .small)]))]))]),
    .skip 1, .pr (.pock 2 [(34549, 1, 6743744, (.pock 2 [(2879, 1, 30339, .small)]))]), .skip 12,
    .pr (.pock 2 [(422267, 1, 1208188, (.pock 2 [(109, 1, 33863, .small), (149, 1, 209356, .small)]))]),
    .skip 1, .pr (.pock 2 [(4721, 1, 3986418, .small)]), .skip 8,
    .pr (.pock 2 [(61297, 1, 1199524, (.pock 2 [(1277, 1, 47092, .small)]))]), .skip 3,
    .pr (.pock 2 [(19, 1, 2985633, .small), (37, 1, 6816935, .small), (53, 1, 1948442, .small)]),
    .skip 2,
    .pr (.pock 2 [(14561, 1, 3312016, (.pock 6 [(2, 5, 7280, .small), (13, 1, 1947, .small)]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_23 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 23).primeFactorsList.length = 23 :=
  checkBlock_spec (p := 376724314301) (n := 23) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 71])
    (es := [
    .pr (.pock 2 [(1141243, 1, 162082027170, (.pock 2 [(190207, 1, 579679, (.pock 2 [(10567, 1, 124551, (.pock 2 [(587, 1, 3531, .small)]))]))]))]),
    .comp 98807, .skip 11, .comp 10597, .skip 1, .comp 1699,
    .pr (.pock 2 [(58461253, 1, 24405652603, (.pock 2 [(43, 1, 29650342, .small), (67, 1, 38746580, .small), (89, 1, 54940102, .small)]))]),
    .skip 2, .comp 647, .skip 4,
    .pr (.pock 2 [(4956898873, 1, 13098076752, (.pock 2 [(92993, 1, 1884446131, (.pock 2 [(1453, 1, 19854, .small)]))]))]),
    .skip 3, .comp 137791, .skip 1, .comp 373, .skip 17, .comp 971, .skip 2, .comp 1637, .skip 3,
    .pr (.pock 2 [(12557477147, 1, 215922016818, (.pock 2 [(60919, 1, 6707838189, (.pock 2 [(13, 1, 48125, .small), (71, 1, 29729, .small)])), (103067, 1, 713459503, (.pock 2 [(1777, 1, 12554, .small)]))]))]),
    .skip 5, .comp 1481, .skip 1, .comp 1579, .skip 6,
    .pr (.pock 2 [(33756659, 1, 128026720625, (.pock 2 [(1298333, 1, 2859745, (.pock 2 [(89, 1, 572937, .small), (521, 1, 611017, .small)]))]))]),
    .skip 4, .comp 3631,
    .pr (.pock 2 [(26993717, 1, 349015993162, (.pock 2 [(16829, 1, 15605965, (.pock 2 [(601, 1, 8719, .small)]))]))]),
    .skip 1, .comp 328357,
    .pr (.pock 2 [(26119, 1, 38551435855, (.pock 2 [(1451, 1, 3837, .small)])), (27631, 1, 232863703562, (.pock 2 [(307, 1, 15636, .small)]))]),
    .skip 4, .comp 36739, .skip 9, .comp 102023, .skip 1, .comp 66763, .skip 3, .comp 1409, .skip 7,
    .comp 307, .skip 2,
    .pr (.pock 2 [(188362157261, 1, 125574771508, (.pock 2 [(9418107863, 1, 67248474196, (.pock 2 [(4709053931, 1, 3139369288, (.pock 2 [(2319731, 1, 1988169436, (.pock 2 [(31, 1, 1712793, .small), (1069, 1, 1776998, .small)]))]))]))]))]),
    .skip 6, .comp 811, .skip 1, .comp 49033, .comp 26153, .skip 7,
    .pr (.pock 2 [(188362157279, 1, 125574771520, (.pock 2 [(48874457, 1, 132061304694, (.pock 2 [(79, 1, 6966489, .small), (4549, 1, 4133187, .small)]))]))]),
    .skip 3,
    .pr (.pock 2 [(20866529, 1, 243096289398, (.pock 2 [(652079, 1, 16344021, (.pock 2 [(991, 1, 553105, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(10383229, 1, 39473349183, (.pock 3 [(3, 4, 9716046, .small), (439, 1, 8576560, .small)]))]),
    .skip 5, .comp 1931, .skip 4, .comp 19541, .skip 2, .comp 12613, .skip 2, .comp 9767, .skip 2,
    .comp 2939, .skip 3, .comp 487, .skip 7, .comp 827251, .skip 2,
    .pr (.pock 2 [(389178011, 1, 140805650227, (.pock 2 [(2, 1, 194589005, .small), (5, 1, 102630811, .small), (13, 1, 199864359, .small), (251, 1, 350121400, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(62787385777, 1, 29898755132, (.pock 2 [(14869, 1, 36956813902, (.pock 2 [(3, 2, 4000, .small), (59, 1, 6943, .small)])), (87973, 1, 44791795096, (.pock 2 [(7331, 1, 8228, (.pock 2 [(733, 1, 2458, .small)]))]))]))]),
    .skip 13,
    .pr (.pock 2 [(19, 1, 221669610457, .small), (23, 1, 60942037468, .small), (29, 1, 113118331408, .small), (179, 1, 141747426969, .small)]),
    .comp 8087, .skip 2, .comp 883, .skip 5, .comp 490949, .skip 2, .comp 3761, .skip 1,
    .comp 19559, .skip 2, .comp 3083, .skip 5,
    .pr (.pock 2 [(188362157369, 1, 125574771580, (.pock 2 [(782053, 1, 5814909389, (.pock 2 [(65171, 1, 382528, (.pock 2 [(7, 3, 61956, .small)]))]))]))]),
    .skip 5, .comp 2683, .skip 5, .comp 929, .skip 9, .comp 461, .skip 4, .comp 12569, .skip 3,
    .pr (.pock 2 [(34881881, 1, 56599858869, (.pock 2 [(7207, 1, 1036468, (.pock 2 [(1201, 1, 572, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(8359391, 1, 287699583371, (.pock 2 [(64303, 1, 5575524, (.pock 2 [(1531, 1, 18553, .small)]))]))]),
    .skip 4, .comp 383,
    .pr (.pock 2 [(20929128601, 1, 136722315161, (.pock 2 [(34881881, 1, 2124589534, (.pock 2 [(7207, 1, 1036468, (.pock 2 [(1201, 1, 572, .small)]))]))]))]),
    .skip 13,
    .pr (.pock 2 [(17123832493, 1, 101047874339, (.pock 2 [(357551, 1, 6316306051, (.pock 2 [(7151, 1, 220513, (.pock 2 [(5, 2, 4252, .small), (13, 1, 546, .small)]))]))]))]),
    .comp 233, .skip 4,
    .pr (.pock 2 [(47941501, 1, 187971258514, (.pock 2 [(5, 3, 47380250, .small), (1031, 1, 7852158, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(62787385811, 1, 65777261326, (.pock 3 [(5, 1, 11835125254, .small), (103, 1, 35517417768, .small), (1399, 1, 54247883417, .small)]))]),
    .skip 1, .comp 241, .skip 2,
    .pr (.pock 2 [(1164181, 1, 355620949956, (.pock 2 [(19403, 1, 237058, (.pock 2 [(89, 1, 15694, .small), (109, 1, 17511, .small)]))]))]),
    .skip 6,
    .pr (.pock 2 [(4941943, 1, 70339545896, (.pock 2 [(113, 1, 2222689, .small), (197, 1, 1393518, .small)]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_24 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 24).primeFactorsList.length = 24 :=
  checkBlock_spec (p := 33177461) (n := 24) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5])
    (es := [
    .pr (.pock 2 [(1658873, 1, 3949813, (.pock 2 [(6689, 1, 168441, (.pock 3 [(2, 5, 3344, .small), (19, 1, 4069, .small)]))]))]),
    .skip 14, .pr (.pock 2 [(107, 1, 27602238, .small), (307, 1, 12415306, .small)]), .skip 2,
    .pr (.pock 2 [(19843, 1, 14190678, (.pock 2 [(3307, 1, 10079, .small)]))]),
    .pr (.pock 2 [(2089, 1, 25980790, .small), (2647, 1, 20572781, .small)]), .skip 1, .comp 17657,
    .skip 3, .pr (.pock 2 [(8573, 1, 23882022, (.pock 2 [(2143, 1, 7430, .small)]))]), .skip 2,
    .pr (.pock 2 [(797, 1, 11747338, .small), (3469, 1, 25221363, .small)]), .skip 4,
    .pr (.pock 2 [(16588763, 1, 11059176, (.pock 2 [(8294381, 1, 5529588, (.pock 2 [(229, 1, 2871523, .small), (1811, 1, 175356, .small)]))]))]),
    .skip 5, .comp 2131, .pr (.pock 2 [(17, 1, 21175853, .small), (2957, 1, 21564821, .small)]),
    .skip 8, .comp 787, .skip 1,
    .pr (.pock 2 [(2, 1, 16588781, .small), (11, 1, 3060257, .small), (293, 1, 18691494, .small)]),
    .skip 6, .comp 1237, .skip 1,
    .pr (.pock 2 [(1031, 1, 528950, .small), (1609, 1, 26924633, .small)]),
    .pr (.pock 2 [(39217, 1, 25178432, (.pock 2 [(19, 1, 29015, .small), (43, 1, 25937, .small)]))]),
    .skip 1, .comp 5503, .skip 2, .comp 2333, .skip 3, .pr (.pock 11 [(2, 14, 16588800, .small)]),
    .skip 4, .pr (.pock 2 [(41, 1, 24210141, .small), (4259, 1, 30418180, .small)]), .skip 3,
    .pr (.pock 2 [(1843201, 1, 13476181, (.pock 7 [(2, 13, 921600, .small)]))]), .skip 1,
    .pr (.pock 2 [(16588811, 1, 11059208, (.pock 2 [(236983, 1, 2928967, (.pock 2 [(127, 1, 191955, .small), (311, 1, 225293, .small)]))]))]),
    .skip 3, .pr (.pock 2 [(13999, 1, 3440635, (.pock 2 [(2333, 1, 6444, .small)]))]), .skip 2,
    .pr (.pock 2 [(921601, 1, 28352461, (.pock 11 [(2, 12, 460800, .small)]))]), .skip 2,
    .pr (.pock 2 [(325271, 1, 549559, (.pock 2 [(2957, 1, 253817, .small)]))]), .skip 2,
    .pr (.pock 11 [(2, 4, 16588824, .small), (3, 1, 22673472, .small), (7, 1, 13787881, .small), (19, 1, 32878657, .small)]),
    .skip 10, .comp 409, .skip 3,
    .pr (.pock 2 [(199, 1, 21768358, .small), (751, 1, 30606470, .small)]), .skip 4, .comp 991,
    .pr (.pock 2 [(13, 1, 30435882, .small), (4051, 1, 11311290, .small)]), .skip 10, .comp 263,
    .skip 3, .comp 1693, .skip 4,
    .pr (.pock 2 [(67, 1, 20076375, .small), (2153, 1, 25181219, .small)]), .skip 2, .comp 1277,
    .skip 6, .pr (.pock 5 [(5, 3, 2253621, .small), (1427, 1, 5294328, .small)]), .skip 2,
    .comp 593, .skip 2, .pr (.pock 2 [(3, 5, 3547936, .small), (3593, 1, 17749047, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_25 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 25).primeFactorsList.length = 25 :=
  checkBlock_spec (p := 1974496270177) (n := 25) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 11, 13])
    (es := [
    .pr (.pock 5 [(2, 5, 987248135088, .small), (73, 1, 1091157654284, .small), (1669, 1, 1235045897669, .small)]),
    .skip 1,
    .pr (.pock 2 [(7, 1, 1523500489183, .small), (47, 1, 376961216668, .small), (149, 1, 861104114141, .small), (179, 1, 783017635997, .small)]),
    .skip 3, .comp 38083, .skip 1, .comp 2741, .skip 2, .comp 47441, .skip 5, .comp 761, .skip 2,
    .comp 22037, .skip 2,
    .pr (.pock 2 [(6619, 1, 1506243255381, (.pock 2 [(1103, 1, 4938, .small)])), (210967, 1, 1879562936721, (.pock 2 [(5023, 1, 183329, .small)]))]),
    .skip 3, .comp 14081, .skip 2, .comp 8369, .skip 4, .comp 15797, .skip 9, .comp 82493, .skip 7,
    .pr (.pock 2 [(31522339, 1, 1510695048402, (.pock 2 [(311, 1, 7448383, .small), (1877, 1, 17054359, .small)]))]),
    .skip 3, .comp 1882163, .skip 4,
    .pr (.pock 2 [(19744962703, 1, 1211243616051, (.pock 2 [(3290827117, 1, 1567060532, (.pock 2 [(6688673, 1, 1723550038, (.pock 2 [(209021, 1, 6546440, (.pock 2 [(1493, 1, 138512, .small)]))]))]))]))]),
    .skip 3, .comp 283, .skip 4, .comp 211, .skip 6, .comp 431, .skip 2, .comp 12049, .skip 1,
    .pr (.pock 2 [(987248135171, 1, 658165423448, (.pock 2 [(2016397, 1, 382003630177, (.pock 2 [(79, 1, 310294, .small), (709, 1, 1219225, .small)]))]))]),
    .skip 2, .comp 359, .skip 6,
    .pr (.pock 2 [(8775773, 1, 263458816324, (.pock 2 [(2193943, 1, 7605670, (.pock 2 [(5009, 1, 266039, .small)]))]))]),
    .skip 14, .comp 902903, .skip 2, .comp 28669, .skip 10,
    .pr (.pock 2 [(42643, 1, 1732835553874, (.pock 2 [(23, 1, 21490, .small), (103, 1, 29400, .small)])), (56467, 1, 1013830245014, (.pock 2 [(3137, 1, 30233, .small)]))]),
    .comp 1135429, .skip 1, .comp 149297, .skip 2, .comp 2530001, .skip 8,
    .pr (.pock 2 [(3589993219, 1, 137751973723, (.pock 2 [(3, 1, 437428569, .small), (7, 1, 77625200, .small), (3307, 1, 1654469246, .small)]))]),
    .skip 2, .comp 39301, .skip 5,
    .pr (.pock 2 [(29, 1, 496566707475, .small), (73, 1, 897585191056, .small), (1319, 1, 1383461716374, .small)]),
    .comp 523, .skip 2, .comp 7669, .skip 7, .comp 537913, .skip 3, .comp 307, .skip 2,
    .comp 4536767, .skip 10,
    .pr (.pock 2 [(1341369749, 1, 684467512997, (.pock 2 [(82051, 1, 319293780, (.pock 2 [(547, 1, 36322, .small)]))]))]),
    .skip 8,
    .pr (.pock 2 [(126198151, 1, 1271112552579, (.pock 2 [(64717, 1, 26165585, (.pock 2 [(5393, 1, 21841, (.pock 2 [(337, 1, 2871, .small)]))]))]))]),
    .skip 5, .comp 7331, .comp 5463329, .skip 2,
    .pr (.pock 2 [(329082711761, 1, 1190966004469, (.pock 2 [(8696689, 1, 155287505211, (.pock 23 [(2, 4, 4348344, .small), (13, 1, 5293058, .small), (181, 1, 6882364, .small)]))]))]),
    .skip 4, .comp 4157, .skip 5, .comp 5419, .skip 5,
    .pr (.pock 2 [(9277, 1, 773766422613, (.pock 2 [(773, 1, 990, .small)])), (152027, 1, 1462493788611, (.pock 2 [(10859, 1, 143629, (.pock 2 [(61, 1, 1495, .small), (89, 1, 8212, .small)]))]))]),
    .skip 3, .comp 185167, .skip 20, .comp 967, .skip 2, .comp 1223, .skip 1, .comp 1369393,
    .skip 8, .comp 643, .skip 9, .comp 48413, .skip 4, .comp 2389,
    .pr (.pock 2 [(2713301, 1, 283862112868, (.pock 2 [(43, 1, 466023, .small), (631, 1, 1454567, .small)]))]),
    .skip 5, .comp 337, .skip 7, .comp 227, .comp 211, .skip 4,
    .pr (.pock 2 [(7897985083, 1, 18714580727, (.pock 2 [(11250691, 1, 69679341, (.pock 2 [(103, 1, 4206253, .small), (331, 1, 3242444, .small)]))]))]),
    .pr (.pock 2 [(403287637, 1, 335621850360, (.pock 2 [(715049, 1, 263892144, (.pock 2 [(89381, 1, 591668, (.pock 2 [(41, 1, 22539, .small), (109, 1, 5962, .small)]))]))]))]),
    .skip 1, .comp 251, .skip 2, .comp 9613, .skip 3, .comp 2130769, .skip 2, .comp 311, .skip 7,
    .pr (.pock 2 [(6577, 1, 1737513628594, (.pock 2 [(137, 1, 3350, .small)])), (636043, 1, 1826793606884, (.pock 2 [(23, 1, 148616, .small), (419, 1, 264580, .small)]))]),
    .skip 8, .comp 883, .skip 3, .comp 419, .skip 1, .comp 4937, .skip 2, .comp 271, .skip 5,
    .comp 223, .skip 2, .comp 239, .skip 2, .comp 25411, .skip 6,
    .pr (.pock 2 [(271744601, 1, 1950046405836, (.pock 2 [(28909, 1, 32192411, (.pock 2 [(11, 1, 17915, .small), (73, 1, 3912, .small)]))]))]),
    .skip 10,
    .pr (.pock 2 [(15494509, 1, 40154592769, (.pock 2 [(127, 1, 607758, .small), (3389, 1, 2611175, .small)]))]),
    .comp 24683, .skip 7,
    .pr (.pock 2 [(12547, 1, 1775173505378, (.pock 2 [(17, 1, 10732, .small), (41, 1, 2315, .small)])), (1077863, 1, 2052512012, (.pock 2 [(538931, 1, 359288, (.pock 2 [(7699, 1, 125466, (.pock 2 [(1283, 1, 3544, .small)]))]))]))]),
    .comp 17837, .skip 5, .comp 4057, .skip 2, .comp 68227, .skip 1,
    .pr (.pock 2 [(240347, 1, 1434339192733, (.pock 2 [(7069, 1, 199515, (.pock 2 [(19, 1, 1821, .small), (31, 1, 2187, .small)]))])), (821519, 1, 1814057812303, (.pock 2 [(410759, 1, 273840, (.pock 2 [(59, 3, 395495, .small)]))]))]),
    .skip 2, .comp 317, .skip 5,
    .pr (.pock 2 [(424440299, 1, 586916132822, (.pock 2 [(116797, 1, 128007185, (.pock 2 [(9733, 1, 42412, (.pock 2 [(811, 1, 3299, .small)]))]))]))]),
    .skip 6,
    .pr (.pock 2 [(329082711827, 1, 908895108856, (.pock 2 [(6367, 1, 293377447695, (.pock 2 [(1061, 1, 4750, .small)])), (138197, 1, 194799095435, (.pock 2 [(34549, 1, 64492, (.pock 2 [(2879, 1, 30339, .small)]))]))]))]),
    .skip 11,
    .pr (.pock 2 [(183742441, 1, 825536484588, (.pock 19 [(2, 3, 91871220, .small), (3, 1, 143838126, .small), (5, 1, 5442012, .small), (7, 1, 175213746, .small), (43, 1, 164152219, .small)]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_26 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 26).primeFactorsList.length = 26 :=
  checkBlock_spec (p := 305216017) (n := 26) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 43])
    (es := [
    .pr (.pock 2 [(908381, 1, 67413687, (.pock 2 [(4129, 1, 93575, .small)]))]), .skip 17,
    .pr (.pock 2 [(200273, 1, 36558593, (.pock 2 [(12517, 1, 819, (.pock 2 [(149, 1, 243, .small)]))]))]),
    .skip 2, .comp 571, .skip 1,
    .pr (.pock 2 [(147163, 1, 302376157, (.pock 2 [(24527, 1, 88765, (.pock 2 [(12263, 1, 8176, (.pock 2 [(6131, 1, 4088, (.pock 2 [(613, 1, 5256, .small)]))]))]))]))]),
    .skip 2, .comp 733, .skip 3,
    .pr (.pock 2 [(121697, 1, 44237716, (.pock 2 [(3803, 1, 19702, .small)]))]), .skip 1,
    .comp 2311, .pr (.pock 2 [(463, 1, 34814974, .small), (691, 1, 85343668, .small)]), .skip 7,
    .pr (.pock 2 [(32189, 1, 33413608, (.pock 2 [(619, 1, 14521, .small)]))]), .comp 701, .skip 7,
    .comp 71429, .skip 5,
    .pr (.pock 2 [(340643, 1, 220418406, (.pock 2 [(941, 1, 148873, .small)]))]), .skip 6,
    .comp 1237, .skip 7, .comp 317, .comp 5651, .skip 13, .comp 271, .skip 5, .comp 1543,
    .pr (.pock 2 [(136379, 1, 228233972, (.pock 2 [(6199, 1, 113728, (.pock 2 [(1033, 1, 492, .small)]))]))]),
    .skip 1, .pr (.pock 2 [(161149, 1, 66058830, (.pock 2 [(1033, 1, 95694, .small)]))]), .skip 6,
    .pr (.pock 2 [(71647, 1, 79796568, (.pock 2 [(11941, 1, 67098, (.pock 2 [(199, 1, 118, .small)]))]))]),
    .skip 2, .comp 743, .skip 1,
    .pr (.pock 2 [(1483, 1, 2871387, .small), (1871, 1, 213960704, .small)]), .skip 3,
    .pr (.pock 2 [(222137, 1, 283272527, (.pock 2 [(27767, 1, 215168, (.pock 2 [(13883, 1, 9256, (.pock 2 [(631, 1, 441, .small)]))]))]))]),
    .skip 5, .comp 509, .skip 2, .comp 599, .skip 4, .comp 577,
    .pr (.pock 2 [(2, 2, 152608134, .small), (7, 1, 299447913, .small), (673, 1, 297634742, .small)]),
    .skip 1, .comp 1213, .skip 6,
    .pr (.pock 2 [(50869381, 1, 155030495, (.pock 2 [(379, 1, 35430, .small), (2237, 1, 9225087, .small)]))]),
    .skip 5, .comp 281, .skip 4, .comp 223,
    .pr (.pock 2 [(1453411, 1, 91452628, (.pock 2 [(3, 3, 520532, .small), (769, 1, 561680, .small)]))]),
    .skip 22, .comp 953, .skip 2,
    .pr (.pock 2 [(195401, 1, 282635551, (.pock 2 [(977, 1, 47271, .small)]))]), .skip 2,
    .pr (.pock 2 [(17, 2, 247919634, .small), (443, 1, 146256098, .small)]), .skip 3,
    .pr (.pock 2 [(193, 1, 53914346, .small), (503, 1, 201962052, .small)]), .skip 2, .comp 2029,
    .skip 2,
    .pr (.pock 2 [(2, 2, 152608194, .small), (3, 2, 202967813, .small), (521, 1, 140982859, .small)]),
    .skip 1, .pr (.pock 2 [(2934773, 1, 80430123, (.pock 2 [(4241, 1, 1356007, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(1541497, 1, 71666416, (.pock 2 [(5839, 1, 1327071, (.pock 2 [(139, 1, 172, .small)]))]))]),
    .skip 1, .comp 5981,
    .pr (.pock 6 [(2, 2, 152608206, .small), (3, 1, 225200245, .small), (4127, 1, 155894482, .small)]),
    .skip 16, .comp 929, .skip 9, .comp 229, .skip 2,
    .pr (.pock 5 [(2, 3, 152608236, .small), (3, 1, 133157179, .small), (11, 1, 234340942, .small), (191, 1, 201461605, .small)]),
    .skip 1, .pr (.pock 2 [(240707, 1, 74549527, (.pock 2 [(1973, 1, 236095, .small)]))]),
    .pr (.pock 2 [(139, 1, 180162564, .small), (157, 1, 202397029, .small)]), .skip 5, .comp 5573,
    .skip 2, .comp 263, .skip 10, .comp 337, .skip 5, .comp 7309, .comp 4159, .skip 2,
    .pr (.pock 2 [(272029, 1, 87979827, (.pock 2 [(22669, 1, 48560, (.pock 2 [(1889, 1, 16170, .small)]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_27 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 27).primeFactorsList.length = 27 :=
  checkBlock_spec (p := 85571500507397) (n := 27) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 19, 31])
    (es := [
    .pr (.pock 2 [(1505798207, 1, 20623035975605, (.pock 2 [(68445373, 1, 956145456, (.pock 2 [(317, 1, 28973126, .small), (947, 1, 55569156, .small)]))]))]),
    .skip 6, .comp 50647, .skip 4, .comp 223, .skip 3, .comp 743, .skip 4, .comp 7057, .skip 9,
    .pr (.pock 2 [(7927691357, 1, 7756340974655, (.pock 2 [(152455603, 1, 7648479563, (.pock 2 [(27529, 1, 150159340, (.pock 2 [(31, 1, 5869, .small), (37, 1, 11116, .small)]))]))]))]),
    .skip 1, .comp 467, .skip 6, .comp 85199, .skip 1,
    .pr (.pock 2 [(73181, 1, 1172050845606, (.pock 2 [(3659, 1, 68685, .small)])), (2248679, 1, 27866395284632, (.pock 2 [(36269, 1, 1246589, (.pock 2 [(9067, 1, 2418, (.pock 2 [(1511, 1, 5469, .small)]))]))]))]),
    .skip 8,
    .pr (.pock 2 [(39057943, 1, 36695906208236, (.pock 2 [(17, 1, 30178564, .small), (4973, 1, 2184960, .small)]))]),
    .comp 907, .skip 4, .comp 401, .skip 2, .comp 6719, .skip 5, .comp 251, .skip 6,
    .pr (.pock 2 [(80400011, 1, 22784432253109, (.pock 2 [(241, 1, 41222174, .small), (457, 1, 5236170, .small)]))]),
    .skip 1, .comp 641, .skip 2, .comp 1753, .skip 6, .comp 16339, .skip 2, .comp 353, .skip 2,
    .comp 283, .skip 10, .comp 576473, .skip 2,
    .pr (.pock 2 [(29895457, 1, 13179537437197, (.pock 2 [(89, 1, 9009522, .small), (3499, 1, 22363590, .small)]))]),
    .skip 2, .comp 1231, .skip 3,
    .pr (.pock 2 [(1426191675127, 1, 21389480382635, (.pock 2 [(3256145377, 1, 576641751524, (.pock 5 [(2, 5, 1628072688, .small), (11, 1, 2847251496, .small), (163, 1, 717248251, .small)]))]))]),
    .skip 10, .pr (.pock 2 [(3203, 1, 6309822110325, .small), (4373, 1, 79458167628033, .small)]),
    .skip 3,
    .pr (.pock 2 [(313763, 1, 23309319684489, (.pock 2 [(2659, 1, 119119, .small)])), (606059, 1, 18788616234157, (.pock 2 [(303029, 1, 202020, (.pock 2 [(71, 1, 186756, .small), (97, 1, 24337, .small)]))]))]),
    .skip 5, .comp 683, .skip 1, .comp 5281, .skip 2, .comp 3818917, .skip 3,
    .pr (.pock 2 [(5801, 1, 71777449033709, (.pock 2 [(5, 2, 3738, .small), (29, 1, 2574, .small)])), (68141, 1, 23171578714089, (.pock 2 [(3407, 1, 53202, .small)]))]),
    .skip 2, .comp 94249, .skip 5, .comp 97387, .skip 5,
    .pr (.pock 2 [(23893, 1, 70322046362565, (.pock 2 [(181, 1, 6360, .small)])), (32609, 1, 63062829260128, (.pock 2 [(1019, 1, 28800, .small)]))]),
    .skip 10, .comp 443, .skip 2, .comp 44519, .comp 421, .skip 10, .comp 107201, .skip 2,
    .comp 3559, .skip 3,
    .pr (.pock 2 [(25256993, 1, 40223826035555, (.pock 2 [(389, 1, 4928415, .small), (2029, 1, 14400036, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(4742905471, 1, 80952163610170, (.pock 2 [(1046999, 1, 167667128, (.pock 2 [(1483, 1, 202287, .small)]))]))]),
    .skip 2, .comp 4349, .skip 10,
    .pr (.pock 2 [(503361767693, 1, 15942330934747, (.pock 2 [(23377381, 1, 272325270694, (.pock 2 [(17, 1, 9242758, .small), (41, 1, 14109818, .small), (43, 1, 21684743, .small)]))]))]),
    .skip 3, .comp 1823, .skip 10, .comp 4357027, .skip 2, .comp 28649, .skip 5, .comp 17519,
    .skip 6, .comp 13933, .skip 8, .comp 3003571, .skip 2, .comp 12689, .skip 2, .comp 821,
    .skip 17, .comp 191671, .skip 1, .comp 35401, .skip 17, .comp 16141, .comp 619, .skip 5,
    .pr (.pock 2 [(10903606079, 1, 71182234635407, (.pock 2 [(1600177, 1, 3564468988, (.pock 2 [(37, 1, 1326366, .small), (53, 1, 537472, .small)]))]))]),
    .skip 4, .comp 47581, .skip 2,
    .pr (.pock 2 [(13730985319, 1, 77596469622446, (.pock 2 [(1320541, 1, 13205155423, (.pock 2 [(1693, 1, 969017, .small)]))]))]),
    .skip 3, .comp 13145801, .skip 2, .comp 20753, .skip 2,
    .pr (.pock 2 [(2376986125223, 1, 83527097126414, (.pock 2 [(10903606079, 1, 998722909804, (.pock 2 [(1600177, 1, 3564468988, (.pock 2 [(37, 1, 1326366, .small), (53, 1, 537472, .small)]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(8682173347, 1, 44533697792368, (.pock 5 [(3, 1, 1415610656, .small), (7, 1, 8432747192, .small), (11, 1, 3605054316, .small), (503, 1, 6124377493, .small)]))]),
    .skip 8, .comp 60217, .skip 2, .comp 752627, .skip 2,
    .pr (.pock 2 [(217002593, 1, 37984588961640, (.pock 2 [(197, 1, 9802516, .small), (1187, 1, 8480974, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(648268943243, 1, 17286683612486, (.pock 2 [(622139101, 1, 404309410804, (.pock 2 [(188527, 1, 604147610, (.pock 2 [(2417, 1, 83346, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(502056421, 1, 81660004755394, (.pock 2 [(363809, 1, 317373376, (.pock 2 [(11369, 1, 260475, (.pock 2 [(7, 2, 4068, .small), (29, 1, 1397, .small)]))]))]))]),
    .skip 2, .comp 233, .skip 19,
    .pr (.pock 2 [(22859, 1, 46113382720056, (.pock 2 [(1039, 1, 13673, .small)])), (68371, 1, 81999185598486, (.pock 2 [(43, 1, 27362, .small), (53, 1, 13239, .small)]))]),
    .skip 8, .comp 863, .skip 5, .comp 947, .skip 5, .comp 180311, .comp 449, .skip 8, .comp 72229,
    .skip 5, .comp 87767, .skip 2, .comp 311, .skip 11, .comp 523, .skip 1, .comp 719, .skip 2,
    .pr (.pock 2 [(14771, 1, 29355726049522, (.pock 2 [(211, 1, 613, .small)])), (265427, 1, 42315117582222, (.pock 2 [(18959, 1, 26068, (.pock 2 [(9479, 1, 6320, (.pock 2 [(677, 1, 254, .small)]))]))]))]),
    .skip 3,
    .pr (.pock 2 [(5231, 1, 23823638931992, (.pock 2 [(523, 1, 496, .small)])), (325543, 1, 73521397712121, (.pock 2 [(23, 1, 19311, .small), (337, 1, 219416, .small)]))]),
    .skip 4, .comp 659, .skip 8, .comp 353, .comp 349, .skip 2,
    .pr (.pock 2 [(13, 2, 58993946380363, .small), (193, 1, 324743431461, .small), (3851, 1, 81288839591489, .small)]),
    .skip 16, .comp 281, .skip 2, .comp 8171, .skip 6, .comp 70841, .skip 5,
    .pr (.pock 2 [(148561632827, 1, 33474086551546, (.pock 2 [(25256993, 1, 30259976491, (.pock 2 [(389, 1, 4928415, .small), (2029, 1, 14400036, .small)]))]))]),
    .skip 2, .comp 239, .skip 11, .comp 2817433, .skip 4, .comp 56983, .skip 2, .comp 1901, .skip 5,
    .pr (.pock 2 [(1222450007263, 1, 74324668119770, (.pock 2 [(54316627, 1, 1021090390832, (.pock 2 [(53, 1, 37564380, .small), (1877, 1, 13762147, .small)]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_28 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 28).primeFactorsList.length = 28 :=
  checkBlock_spec (p := 148597987) (n := 28) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31])
    (es := [
    .pr (.pock 2 [(97, 1, 128871101, .small), (653, 1, 50532781, .small)]), .skip 1,
    .pr (.pock 2 [(251861, 1, 142201560, (.pock 2 [(7, 2, 111509, .small), (257, 1, 5289, .small)]))]),
    .skip 9, .comp 239, .skip 2,
    .pr (.pock 5 [(2, 8, 74299008, .small), (211, 1, 13300991, .small)]), .skip 5, .comp 1303,
    .skip 1,
    .pr (.pock 2 [(36709, 1, 54855287, (.pock 2 [(19, 1, 22304, .small), (23, 1, 34740, .small)]))]),
    .skip 2, .comp 2657,
    .pr (.pock 2 [(1238317, 1, 90967680, (.pock 2 [(2789, 1, 1205101, .small)]))]), .skip 5,
    .pr (.pock 2 [(156749, 1, 57973226, (.pock 2 [(149, 1, 11793, .small), (263, 1, 45145, .small)]))]),
    .skip 1, .comp 223, .skip 9,
    .pr (.pock 7 [(2, 2, 74299038, .small), (3, 1, 99791908, .small), (11, 1, 141768922, .small), (199, 1, 61857351, .small)]),
    .skip 1, .pr (.pock 2 [(233, 1, 88318253, .small), (1993, 1, 12998372, .small)]), .skip 14,
    .comp 1579,
    .pr (.pock 2 [(119069, 1, 131295389, (.pock 3 [(17, 2, 15676, .small), (103, 1, 89840, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(2751817, 1, 113940757, (.pock 2 [(114659, 1, 971872, (.pock 2 [(57329, 1, 38220, (.pock 2 [(3583, 1, 46675, .small)]))]))]))]),
    .skip 1, .comp 599, .skip 2,
    .pr (.pock 2 [(127, 1, 97453314, .small), (337, 1, 54867785, .small)]), .skip 5,
    .pr (.pock 2 [(7429907, 1, 129358857, (.pock 2 [(457, 1, 250787, .small), (739, 1, 6766437, .small)]))]),
    .skip 14, .comp 257, .skip 8, .comp 2389, .skip 5, .comp 1873, .skip 3,
    .pr (.pock 13 [(2, 6, 74299104, .small), (499, 1, 76682210, .small)]), .skip 1, .comp 4973,
    .skip 8,
    .pr (.pock 2 [(1350893, 1, 17363096, (.pock 2 [(457, 1, 1065938, .small), (739, 1, 286826, .small)]))]),
    .skip 2, .comp 1109, .skip 5,
    .pr (.pock 2 [(18574781, 1, 70511326, (.pock 2 [(6983, 1, 5000192, (.pock 2 [(3491, 1, 2328, .small)]))]))]),
    .pr (.pock 2 [(239, 1, 89030845, .small), (829, 1, 116145467, .small)]), .skip 7, .comp 349,
    .pr (.pock 2 [(41, 1, 140414747, .small), (3319, 1, 82544372, .small)]), .skip 4, .comp 461,
    .skip 3,
    .pr (.pock 2 [(109103, 1, 17354395, (.pock 2 [(7793, 1, 60302, (.pock 2 [(487, 1, 3717, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(728423, 1, 36271045, (.pock 2 [(29, 1, 472396, .small), (661, 1, 670799, .small)]))]),
    .skip 2, .pr (.pock 2 [(50647, 1, 32378831, (.pock 2 [(367, 1, 37980, .small)]))]), .skip 5,
    .pr (.pock 2 [(487, 1, 63950409, .small), (1453, 1, 7388276, .small)]), .skip 4,
    .pr (.pock 2 [(13, 2, 85772172, .small), (379, 1, 8021646, .small)]),
    .pr (.pock 2 [(24766387, 1, 117935177, (.pock 2 [(89, 1, 7702657, .small), (2441, 1, 20690682, .small)]))]),
    .skip 7,
    .pr (.pock 2 [(10614167, 1, 85832026, (.pock 2 [(5307083, 1, 3538056, (.pock 2 [(149, 1, 171680, .small), (1619, 1, 127431, .small)]))]))]),
    .pr (.pock 2 [(225149, 1, 8687604, (.pock 2 [(17, 1, 30847, .small), (43, 1, 192339, .small)]))]),
    .skip 2, .pr (.pock 2 [(449, 1, 63004160, .small), (4243, 1, 3034508, .small)]), .skip 2,
    .pr (.pock 2 [(147419, 1, 63238823, (.pock 2 [(73709, 1, 49140, (.pock 2 [(18427, 1, 4914, (.pock 2 [(37, 1, 17644, .small), (83, 1, 6299, .small)]))]))]))]),
    .skip 1, .comp 359, .skip 2,
    .pr (.pock 2 [(73, 1, 83750619, .small), (1381, 1, 24840908, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_29 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 29).primeFactorsList.length = 29 :=
  checkBlock_spec (p := 145412255489161) (n := 29) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 79])
    (es := [
    .pr (.pock 2 [(1644191039, 1, 36574449671469, (.pock 2 [(104579, 1, 481846905, (.pock 2 [(52289, 1, 34860, (.pock 3 [(2, 6, 26144, .small), (43, 1, 35607, .small)]))]))]))]),
    .skip 7, .comp 1663, .skip 6, .comp 271, .skip 2, .comp 10607021, .skip 1,
    .pr (.pock 2 [(6197, 1, 55838596281785, (.pock 2 [(1549, 1, 2892, .small)])), (70423, 1, 108365772748938, (.pock 2 [(11, 2, 57158, .small), (97, 1, 32364, .small)]))]),
    .skip 3, .comp 1093, .skip 1, .comp 84239, .skip 2,
    .pr (.pock 2 [(9618484951, 1, 1630115631487, (.pock 2 [(1124969, 1, 2021489914, (.pock 2 [(29, 1, 516855, .small), (373, 1, 667626, .small)]))]))]),
    .skip 20, .comp 3041, .skip 3, .comp 1109, .skip 1, .comp 229, .skip 6, .comp 419189, .skip 4,
    .comp 23417, .skip 9,
    .pr (.pock 2 [(38714658011, 1, 134966940701632, (.pock 2 [(368957, 1, 29393948089, (.pock 2 [(13177, 1, 166992, (.pock 3 [(3, 3, 9790, .small), (61, 1, 4290, .small)]))]))]))]),
    .skip 2, .comp 1168327, .skip 2,
    .pr (.pock 2 [(1009807329787, 1, 22914661226742, (.pock 2 [(625655099, 1, 58023054890, (.pock 2 [(1728329, 1, 226694364, (.pock 2 [(4409, 1, 1200927, .small)]))]))]))]),
    .skip 10,
    .pr (.pock 2 [(1296587209, 1, 26677183816763, (.pock 13 [(2, 3, 648293604, .small), (7, 1, 1005537329, .small), (19, 1, 252489375, .small), (61, 1, 746498399, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(3, 1, 133073751265445, .small), (11, 2, 115406014854133, .small), (13, 1, 46675539702777, .small), (2687, 1, 95562174145302, .small)]),
    .skip 1, .comp 96797, .skip 8, .comp 34747, .comp 3299, .skip 4,
    .pr (.pock 2 [(3235409743, 1, 6411592695843, (.pock 2 [(539234957, 1, 1489315596, (.pock 2 [(334513, 1, 275058423, (.pock 2 [(23, 1, 24618, .small), (101, 1, 266039, .small)]))]))]))]),
    .skip 6,
    .pr (.pock 2 [(3178919, 1, 137835491984657, (.pock 2 [(1589459, 1, 1059640, (.pock 2 [(113, 1, 443003, .small), (541, 1, 1373456, .small)]))])), (7623779, 1, 42524783934014, (.pock 2 [(3811889, 1, 2541260, (.pock 2 [(47, 1, 3267762, .small), (137, 1, 3161967, .small)]))]))]),
    .skip 1, .comp 49037, .skip 3,
    .pr (.pock 2 [(13549073, 1, 119938776779441, (.pock 2 [(11927, 1, 2893743, (.pock 2 [(67, 1, 3409, .small), (89, 1, 6563, .small)]))]))]),
    .skip 4, .comp 1071241, .skip 6,
    .pr (.pock 2 [(162958667, 1, 122046306753022, (.pock 2 [(2, 1, 81479333, .small), (13, 1, 1394192, .small), (701, 1, 156351562, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(287375998991, 1, 17146784425181, (.pock 2 [(1571477, 1, 26315397908, (.pock 2 [(2999, 1, 962805, .small)]))]))]),
    .skip 2, .comp 269, .skip 3, .comp 1002979, .skip 2, .comp 8443, .skip 4, .comp 383, .skip 2,
    .comp 2637451, .skip 3, .comp 1153, .skip 2, .comp 20727493, .skip 4, .comp 1091, .skip 5,
    .pr (.pock 2 [(487960588891, 1, 29697423981920, (.pock 2 [(5421784321, 1, 274928352545, (.pock 13 [(2, 8, 2710892160, .small), (3, 2, 1154465040, .small), (5, 1, 2248792735, .small), (29, 1, 2541515647, .small)]))]))]),
    .comp 808867, .skip 5, .comp 1901, .skip 1, .comp 3533, .comp 2957, .skip 11,
    .pr (.pock 2 [(17431, 1, 81794493294651, (.pock 2 [(7, 1, 1425, .small), (83, 1, 12515, .small)])), (37799, 1, 1628278971171, (.pock 2 [(18899, 1, 12600, (.pock 2 [(859, 1, 4432, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(743573, 1, 7360507507769, (.pock 2 [(185893, 1, 644430, (.pock 2 [(2213, 1, 111882, .small)]))])), (2037071, 1, 44013293631198, (.pock 2 [(29101, 1, 811923, (.pock 2 [(5, 2, 1539, .small), (97, 1, 21945, .small)]))]))]),
    .skip 5, .comp 34420271, .skip 2, .comp 8863, .skip 2, .comp 443, .skip 1,
    .pr (.pock 2 [(36353063872399, 1, 67859052561812, (.pock 2 [(87149, 1, 18400081497541, (.pock 2 [(21787, 1, 5810, (.pock 2 [(3631, 1, 7954, .small)]))])), (109141, 1, 33996450678589, (.pock 2 [(17, 1, 45254, .small), (107, 1, 53539, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(2507107853269, 1, 131691379543649, (.pock 11 [(3, 2, 1145674155312, .small), (409, 1, 1294539657743, .small), (859, 1, 475989427262, .small)]))]),
    .skip 8, .comp 809, .skip 8, .comp 236069, .skip 3, .comp 7349, .skip 7,
    .pr (.pock 2 [(20321911, 1, 127065287947206, (.pock 2 [(32257, 1, 18193860, (.pock 5 [(2, 9, 16128, .small)]))]))]),
    .skip 3, .comp 1777, .skip 4, .comp 79801, .skip 2, .comp 307, .skip 6, .comp 337, .skip 2,
    .comp 1009, .skip 4,
    .pr (.pock 2 [(33788861, 1, 78889156159117, (.pock 2 [(14197, 1, 13662240, (.pock 2 [(13, 2, 416, .small)]))]))]),
    .skip 2, .comp 709, .skip 2, .comp 359, .comp 229, .skip 20,
    .pr (.pock 2 [(12117687957481, 1, 119596697555447, (.pock 2 [(14425818997, 1, 2094452198279, (.pock 2 [(1159259, 1, 2593723714, (.pock 2 [(579629, 1, 386420, (.pock 2 [(127, 1, 111272, .small), (163, 1, 521321, .small)]))]))]))]))]),
    .skip 4,
    .pr (.pock 2 [(581049379, 1, 19842120666663, (.pock 2 [(13, 3, 16101092, .small), (2099, 1, 313949024, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(56890553791, 1, 202105464395, (.pock 2 [(38701057, 1, 50439623692, (.pock 2 [(6299, 1, 36514424, (.pock 2 [(47, 1, 5040, .small), (67, 1, 4505, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(93142411, 1, 4517183457601, (.pock 2 [(134989, 1, 20880122, (.pock 2 [(1607, 1, 129402, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(61, 1, 36042231799279, .small), (197, 1, 123881882363797, .small), (1019, 1, 36493587284928, .small)]),
    .skip 6, .comp 541, .skip 5, .comp 1727683, .skip 7,
    .pr (.pock 3 [(2, 3, 72706127744924, .small), (1489, 1, 121171166122035, .small), (3863, 1, 73641227289569, .small)]),
    .skip 3,
    .pr (.pock 2 [(757355497343, 1, 4322407053266, (.pock 2 [(24971, 1, 698864310877, (.pock 2 [(227, 1, 8859, .small)])), (84719, 1, 78848178587, (.pock 2 [(42359, 1, 28240, (.pock 2 [(21179, 1, 14120, (.pock 2 [(10589, 1, 7060, (.pock 2 [(2647, 1, 706, .small)]))]))]))]))]))]),
    .skip 7, .comp 1303, .skip 3,
    .pr (.pock 11 [(2, 3, 72706127744940, .small), (3, 1, 40183604205463, .small), (5, 1, 17404582918507, .small), (17, 1, 102561060246590, .small), (101, 1, 20143055349518, .small), (131, 1, 75109489419324, .small)]),
    .skip 2, .comp 811, .skip 7, .comp 281, .skip 2, .comp 8093, .skip 18, .comp 353, .skip 1,
    .comp 521, .comp 409, .skip 1, .comp 2357, .comp 503, .skip 5,
    .pr (.pock 2 [(7, 1, 99824102323028, .small), (59, 1, 136276540019100, .small), (151, 1, 5948966205201, .small), (1187, 1, 110585517225738, .small)]),
    .skip 5, .comp 3853, .skip 1, .comp 16001, .skip 12,
    .pr (.pock 2 [(36207113, 1, 5401976721321, (.pock 2 [(4525889, 1, 3975683, (.pock 2 [(70717, 1, 275989, (.pock 2 [(71, 1, 3664, .small), (83, 1, 60902, .small)]))]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_30 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 30).primeFactorsList.length = 30 :=
  checkBlock_spec (p := 951267841) (n := 30) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7])
    (es := [
    .pr (.pock 2 [(123863, 1, 508221282, (.pock 2 [(3643, 1, 42587, .small)]))]), .skip 2,
    .pr (.pock 2 [(1248383, 1, 455763172, (.pock 2 [(624191, 1, 416128, (.pock 2 [(37, 1, 535032, .small), (241, 1, 345293, .small)]))]))]),
    .skip 2, .comp 4787, .skip 2,
    .pr (.pock 2 [(367853, 1, 734982050, (.pock 2 [(2243, 1, 53512, .small)]))]), .skip 5,
    .comp 4243, .skip 4,
    .pr (.pock 2 [(23781697, 1, 937780063, (.pock 2 [(123863, 1, 16659392, (.pock 2 [(3643, 1, 42587, .small)]))]))]),
    .comp 563, .skip 4, .comp 457, .skip 2,
    .pr (.pock 2 [(5807, 1, 447242885, (.pock 2 [(2903, 1, 1936, .small)])), (11701, 1, 37534137, (.pock 3 [(5, 2, 3104, .small), (13, 1, 7353, .small)]))]),
    .comp 13859, .skip 2, .comp 127979, .skip 2,
    .pr (.pock 2 [(251, 1, 175468381, .small), (1327, 1, 434738131, .small)]), .skip 1, .comp 719,
    .skip 2, .comp 4129, .skip 3,
    .pr (.pock 2 [(353, 1, 772215246, .small), (2089, 1, 67824549, .small)]), .skip 8, .comp 907,
    .skip 14,
    .pr (.pock 2 [(1288981, 1, 731476835, (.pock 3 [(3, 3, 1283861, .small), (11, 1, 111473, .small), (31, 1, 601702, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(67947713, 1, 348792454, (.pock 3 [(2, 6, 33973856, .small), (461, 1, 4656906, .small)]))]),
    .skip 3, .comp 389, .skip 17,
    .pr (.pock 2 [(8101, 1, 82412698, (.pock 5 [(3, 4, 3439, .small), (5, 2, 5306, .small)])), (19571, 1, 850510043, (.pock 2 [(19, 1, 7401, .small), (103, 1, 359, .small)]))]),
    .skip 10, .comp 5303, .skip 3, .comp 683, .skip 1, .comp 229, .skip 2, .comp 503,
    .pr (.pock 2 [(26424113, 1, 577051825, (.pock 2 [(11549, 1, 7196803, (.pock 2 [(2887, 1, 770, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(566231, 1, 704390485, (.pock 2 [(8089, 1, 497095, (.pock 2 [(337, 1, 2482, .small)]))]))]),
    .skip 4, .comp 2797, .pr (.pock 2 [(107, 1, 630019362, .small), (433, 1, 489241611, .small)]),
    .skip 4,
    .pr (.pock 2 [(11061257, 1, 7446075, (.pock 2 [(6091, 1, 10132069, (.pock 2 [(7, 1, 5254, .small), (29, 1, 4095, .small)]))]))]),
    .skip 3,
    .pr (.pock 2 [(33413, 1, 472615526, (.pock 2 [(8353, 1, 28958, (.pock 5 [(2, 5, 4176, .small), (29, 1, 8320, .small)]))]))]),
    .skip 7, .comp 811, .skip 6, .comp 22639, .skip 2,
    .pr (.pock 2 [(1910177, 1, 527757584, (.pock 2 [(59693, 1, 1230749, (.pock 2 [(14923, 1, 51734, (.pock 2 [(829, 1, 3759, .small)]))]))]))]),
    .skip 10,
    .pr (.pock 3 [(2, 3, 475634084, .small), (53, 1, 396470899, .small), (233, 1, 417426451, .small)]),
    .skip 3, .comp 1879, .skip 5,
    .pr (.pock 2 [(141811, 1, 609461812, (.pock 2 [(29, 1, 86545, .small), (163, 1, 74478, .small)]))]),
    .skip 8, .comp 383, .skip 4, .comp 11047, .skip 15,
    .pr (.pock 2 [(1887437, 1, 268198481, (.pock 2 [(53, 1, 1457896, .small), (307, 1, 329472, .small)]))]),
    .skip 4, .comp 467, .skip 3, .comp 7741, .skip 1, .comp 677, .comp 2399, .skip 1,
    .pr (.pock 2 [(120049, 1, 385257280, (.pock 2 [(41, 1, 21582, .small), (61, 1, 99425, .small)]))]),
    .skip 5, .comp 431, .pr (.pock 2 [(151, 1, 707607612, .small), (229, 1, 720697857, .small)]),
    .skip 4, .comp 487, .skip 5, .comp 809, .skip 2,
    .pr (.pock 2 [(475159, 1, 386727510, (.pock 2 [(79193, 1, 218724, (.pock 2 [(521, 1, 1850, .small)]))]))]),
    .pr (.pock 7 [(2, 5, 475634160, .small), (3, 3, 688541630, .small), (5, 1, 356588475, .small), (17, 1, 202397174, .small)]),
    .skip 5,
    .pr (.pock 2 [(11324623, 1, 837365654, (.pock 2 [(1887437, 1, 6830725, (.pock 2 [(53, 1, 1457896, .small), (307, 1, 329472, .small)]))]))]),
    .skip 7, .comp 1787, .skip 5, .comp 2621, .comp 1613, .skip 2,
    .pr (.pock 2 [(19818091, 1, 906918043, (.pock 2 [(12953, 1, 17399801, (.pock 2 [(1619, 1, 5232, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(475634189, 1, 317089460, (.pock 2 [(95203, 1, 151805411, (.pock 2 [(41, 1, 22652, .small), (43, 1, 40115, .small)]))]))]),
    .skip 6,
    .pr (.pock 2 [(13212061, 1, 769631193, (.pock 2 [(12953, 1, 10881233, (.pock 2 [(1619, 1, 5232, .small)]))]))]),
    .skip 26, .pr (.pock 2 [(59, 1, 460761577, .small), (563, 1, 784675548, .small)]), .skip 2,
    .pr (.pock 2 [(328931, 1, 463407080, (.pock 2 [(37, 1, 252382, .small), (127, 1, 11481, .small)]))]),
    .skip 1, .comp 281, .skip 2,
    .pr (.pock 2 [(139, 1, 889413327, .small), (449, 1, 340583207, .small)])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_31 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 31).primeFactorsList.length = 31 :=
  checkBlock_spec (p := 2609815945304401) (n := 31) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 11])
    (es := [
    .pr (.pock 2 [(310692374441, 1, 226754221841852, (.pock 2 [(1109615623, 1, 25719453742, (.pock 2 [(761, 1, 810699704, .small), (3329, 1, 282441252, .small)]))]))]),
    .skip 5, .comp 919, .skip 1, .comp 1621, .skip 2, .comp 5754379, .skip 6, .comp 73243, .skip 1,
    .pr (.pock 2 [(2249841332159, 1, 507648269857253, (.pock 2 [(201130103, 1, 857235299481, (.pock 2 [(100565051, 1, 67043368, (.pock 2 [(743, 1, 98653912, .small), (2707, 1, 99624079, .small)]))]))]))]),
    .skip 8, .comp 787, .comp 141923, .skip 8,
    .pr (.pock 2 [(21517, 1, 263628193897639, (.pock 2 [(163, 1, 3295, .small)])), (2816657, 1, 443566281912477, (.pock 2 [(176041, 1, 888041, (.pock 2 [(3, 3, 169536, .small), (163, 1, 27812, .small)]))]))]),
    .skip 1, .comp 622997, .skip 2,
    .pr (.pock 2 [(4129455609659, 1, 1472878671673267, (.pock 2 [(53, 1, 3820287434888, .small), (191, 1, 2166263854734, .small), (1709, 1, 4074180861720, .small)]))]),
    .skip 5, .comp 229, .skip 3,
    .pr (.pock 2 [(217484662108709, 1, 1890284271983681, (.pock 2 [(11635173449, 1, 111716810694181, (.pock 2 [(241, 1, 11629007079, .small), (997, 1, 400578226, .small)]))]))]),
    .skip 10, .comp 2377, .skip 2, .comp 673, .comp 228731, .skip 5, .comp 5099, .skip 5, .comp 241,
    .skip 11, .comp 353, .skip 1,
    .pr (.pock 2 [(1981922939, 1, 1303996791808699, (.pock 2 [(2, 1, 990961469, .small), (31, 1, 455942255, .small), (1303, 1, 1357982601, .small)]))]),
    .skip 8, .comp 21121, .comp 653, .skip 4, .comp 211, .skip 2, .comp 6719, .skip 5, .comp 3253,
    .comp 7466759, .skip 10, .comp 3313, .skip 2, .comp 25523, .comp 1229, .skip 2,
    .pr (.pock 2 [(23053, 1, 1680550418705837, (.pock 2 [(17, 1, 11285, .small), (113, 1, 7904, .small)])), (324319, 1, 2459013640102180, (.pock 2 [(191, 1, 76686, .small), (283, 1, 46608, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(255247, 1, 2153632464274223, (.pock 2 [(2239, 1, 6520, .small)])), (36516673, 1, 2111972515000762, (.pock 2 [(63397, 1, 35981875, (.pock 2 [(587, 1, 62235, .small)]))]))]),
    .pr (.pock 2 [(269387, 1, 2481168032952076, (.pock 2 [(797, 1, 106908, .small)])), (3222881, 1, 1136182383777121, (.pock 2 [(20143, 1, 3047968, (.pock 2 [(373, 1, 17910, .small)]))]))]),
    .skip 4, .comp 1453, .skip 2,
    .pr (.pock 2 [(219644499689, 1, 1801538491177402, (.pock 2 [(4755857, 1, 181080847297, (.pock 2 [(42463, 1, 879594, (.pock 2 [(337, 1, 1461, .small)]))]))]))]),
    .skip 6, .comp 3079, .skip 1, .comp 3179287, .skip 11, .comp 499, .skip 3, .comp 311, .skip 5,
    .pr (.pock 2 [(23663, 1, 2242705233452649, (.pock 2 [(11831, 1, 7888, (.pock 2 [(13, 2, 9168, .small)]))])), (201511, 1, 1425704885447214, (.pock 2 [(2239, 1, 176474, .small)]))]),
    .skip 2, .comp 26783, .skip 2, .comp 24078559, .skip 2,
    .pr (.pock 2 [(7, 1, 1262368044994132, .small), (41, 1, 1347592826565503, .small), (197, 1, 1528193049579950, .small), (2273, 1, 1911689452607804, .small)]),
    .skip 5,
    .pr (.pock 2 [(157976209, 1, 1094172827769155, (.pock 2 [(84389, 1, 12273301, (.pock 2 [(17, 2, 13094, .small), (73, 1, 44463, .small)]))]))]),
    .skip 2, .comp 563, .skip 4, .comp 764251, .skip 12, .comp 3230369, .skip 2, .comp 1732271,
    .skip 8, .comp 659, .skip 7,
    .pr (.pock 2 [(1202498399, 1, 1441569902042615, (.pock 2 [(29, 1, 1087123310, .small), (1753, 1, 486163581, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(87107389, 1, 2220577135309835, (.pock 2 [(426997, 1, 17714768, (.pock 2 [(29, 1, 413449, .small), (409, 1, 395042, .small)]))]))]),
    .comp 5630201, .skip 8, .comp 439, .skip 1, .comp 3469, .skip 6,
    .pr (.pock 2 [(3, 6, 654527063988631, .small), (113, 1, 1934753392569881, .small), (1039, 1, 782818879928618, .small)]),
    .skip 1, .comp 719, .skip 2, .comp 4339567, .skip 6, .comp 701, .skip 2, .comp 3593, .skip 4,
    .pr (.pock 2 [(350593222099, 1, 1343217311738499, (.pock 2 [(661, 1, 21227747126, .small), (2333, 1, 90570188958, .small)]))]),
    .skip 9, .comp 18461477, .skip 4, .comp 126173,
    .pr (.pock 2 [(256556407, 1, 814987078821617, (.pock 2 [(42759401, 1, 154748309, (.pock 2 [(67, 1, 33978643, .small), (3191, 1, 20416356, .small)]))]))]),
    .skip 8, .comp 37277, .skip 4, .comp 2003, .skip 12, .comp 211, .skip 1, .comp 1979, .skip 2,
    .comp 124001, .skip 2,
    .pr (.pock 2 [(8074475881, 1, 876584434225733, (.pock 2 [(293831, 1, 3911502979, (.pock 2 [(29383, 1, 85593, (.pock 2 [(59, 1, 1699, .small), (83, 1, 20154, .small)]))]))]))]),
    .skip 6, .comp 1033, .skip 1, .comp 711709, .skip 2, .comp 8861663, .skip 2, .comp 337,
    .pr (.pock 2 [(2670243557, 1, 1615149591254804, (.pock 2 [(62723, 1, 2486780924, (.pock 2 [(2851, 1, 41227, .small)]))]))]),
    .skip 2, .comp 131261651, .skip 2, .comp 82073, .skip 7, .comp 3119, .skip 5, .comp 431,
    .skip 2, .comp 2239,
    .pr (.pock 2 [(49831, 1, 818761410686406, (.pock 2 [(11, 1, 48534, .small), (151, 1, 12491, .small)])), (184181, 1, 551612892377708, (.pock 2 [(9209, 1, 154620, (.pock 2 [(1151, 1, 7620, .small)]))]))]),
    .skip 1, .comp 739, .skip 8,
    .pr (.pock 2 [(65397841, 1, 1136333163208492, (.pock 7 [(2, 4, 32698920, .small), (3, 1, 56104771, .small), (5, 1, 59773883, .small), (43, 1, 62266489, .small)]))]),
    .skip 17,
    .pr (.pock 2 [(652453986326299, 1, 1217914107809092, (.pock 2 [(8364794696491, 1, 339832279666550, (.pock 2 [(10651, 1, 3193723201063, (.pock 2 [(5, 2, 10255, .small), (71, 1, 6029, .small)])), (68351, 1, 5729584148629, (.pock 2 [(1367, 1, 5644, .small)]))]))]))]),
    .skip 5,
    .pr (.pock 2 [(17169841745429, 1, 393257706867394, (.pock 2 [(5619073, 1, 3812337511861, (.pock 2 [(14633, 1, 524941, (.pock 2 [(31, 1, 12979, .small), (59, 1, 12782, .small)]))]))]))]),
    .comp 7499, .skip 14,
    .pr (.pock 2 [(230603707, 1, 2586582795802831, (.pock 2 [(2, 1, 115301853, .small), (3, 3, 92269702, .small), (449, 1, 143886962, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(300039197, 1, 222868120950505, (.pock 2 [(179021, 1, 2619920, (.pock 2 [(8951, 1, 5458, (.pock 2 [(179, 1, 1170, .small)]))]))]))]),
    .comp 131111, .skip 4, .comp 383, .skip 3, .comp 433, .skip 10, .comp 353, .skip 2, .comp 17659,
    .skip 3, .comp 3187, .skip 2, .comp 9619, .skip 2, .comp 11801, .skip 4, .comp 3123721, .skip 6,
    .comp 328381, .skip 1,
    .pr (.pock 2 [(256981, 1, 736406719089840, (.pock 2 [(4283, 1, 115276, .small)])), (39982979, 1, 1727137375920640, (.pock 2 [(2855927, 1, 25335000, (.pock 2 [(1427963, 1, 951976, (.pock 2 [(713981, 1, 475988, (.pock 2 [(1231, 1, 571322, .small)]))]))]))]))]),
    .skip 2, .comp 4349, .skip 11, .comp 2371, .skip 2, .comp 761, .skip 2,
    .pr (.pock 2 [(681299527, 1, 2306389280028282, (.pock 2 [(113549921, 1, 313614068, (.pock 2 [(149, 1, 80118805, .small), (433, 1, 45313953, .small)]))]))]),
    .comp 8329, .skip 5, .comp 5663081, .skip 2, .comp 14621, .skip 5, .comp 1213, .skip 2,
    .comp 4271, .skip 1, .comp 36596633,
    .pr (.pock 2 [(155017771, 1, 1344792840846448, (.pock 2 [(431, 1, 70812438, .small), (631, 1, 128842143, .small)]))]),
    .skip 8, .comp 13469, .skip 4, .comp 313, .comp 42787, .skip 1, .comp 35591, .skip 5,
    .pr (.pock 2 [(134015402347, 1, 1636576664080759, (.pock 2 [(3190842913, 1, 125636477767, (.pock 5 [(2, 5, 1595421456, .small), (3, 1, 2114826093, .small), (1061, 1, 2027254284, .small)]))]))]),
    .skip 3, .comp 216551, .skip 16, .comp 307, .comp 2394313, .skip 2, .comp 1093, .skip 1,
    .pr (.pock 2 [(652453986326383, 1, 2261840485931462, (.pock 2 [(1169272376929, 1, 574999986545015, (.pock 2 [(4059973531, 1, 1023221848382, (.pock 2 [(3, 5, 3201792157, .small), (5, 1, 2326837963, .small), (79, 1, 1968180620, .small)]))]))]))])
    ]) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma case_32 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 32).primeFactorsList.length = 32 :=
  checkBlock_spec (p := 1140850357) (n := 32) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17])
    (es := [
    .pr (.pock 2 [(95070863, 1, 585608657, (.pock 2 [(1533401, 1, 94720118, (.pock 2 [(5, 2, 719419, .small), (17, 1, 470760, .small), (41, 1, 193342, .small)]))]))]),
    .skip 2, .comp 1523, .skip 1, .comp 6883, .comp 443, .skip 13, .comp 8831, .skip 5,
    .pr (.pock 2 [(142606301, 1, 1011106637, (.pock 2 [(1426063, 1, 141592206, (.pock 2 [(31, 1, 893872, .small), (41, 1, 441776, .small)]))]))]),
    .skip 8, .comp 29581,
    .pr (.pock 2 [(2, 2, 570425214, .small), (3, 1, 736440707, .small), (3049, 1, 21353123, .small)]),
    .skip 5, .pr (.pock 2 [(53, 1, 659818477, .small), (1049, 1, 529219349, .small)]), .skip 5,
    .comp 12347, .skip 1, .comp 303337, .skip 2, .comp 353, .skip 3, .comp 227, .skip 4, .comp 337,
    .skip 14, .comp 6607, .skip 3,
    .pr (.pock 3 [(2, 1, 570425259, .small), (3, 1, 1122927192, .small), (17, 1, 629686934, .small), (641, 1, 260989259, .small)]),
    .skip 1, .comp 3637, .skip 6,
    .pr (.pock 2 [(970111, 1, 665410351, (.pock 2 [(3593, 1, 848278, .small)]))]), .skip 1,
    .pr (.pock 2 [(851381, 1, 573678789, (.pock 2 [(42569, 1, 242733, (.pock 2 [(313, 1, 3159, .small)]))]))]),
    .skip 2, .comp 41131,
    .pr (.pock 2 [(157, 1, 731107625, .small), (1103, 1, 1053602533, .small)]), .skip 1,
    .pr (.pock 2 [(178481, 1, 935808792, (.pock 3 [(23, 1, 178479, .small), (97, 1, 123171, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(570425279, 1, 380283520, (.pock 2 [(285212639, 1, 190141760, (.pock 2 [(178481, 1, 44788604, (.pock 3 [(23, 1, 178479, .small), (97, 1, 123171, .small)]))]))]))]),
    .skip 3, .comp 2551, .skip 7, .comp 487, .skip 2,
    .pr (.pock 2 [(10151, 1, 772263069, (.pock 2 [(5, 2, 9393, .small), (29, 1, 4638, .small)])), (28097, 1, 151748377, (.pock 2 [(439, 1, 526, .small)]))]),
    .comp 2459, .skip 2, .comp 15271, .skip 10,
    .pr (.pock 2 [(61211, 1, 985303799, (.pock 2 [(6121, 1, 27165, (.pock 2 [(3, 2, 2424, .small), (17, 1, 3185, .small)]))]))]),
    .pr (.pock 2 [(17, 2, 220181551, .small), (241, 1, 1050229159, .small)]), .skip 4,
    .pr (.pock 2 [(311, 1, 1115101528, .small), (449, 1, 57810940, .small)]), .skip 3, .comp 421,
    .skip 8, .pr (.pock 2 [(40013, 1, 933335851, (.pock 2 [(1429, 1, 10454, .small)]))]), .skip 1,
    .pr (.pock 2 [(553811, 1, 168521405, (.pock 2 [(55381, 1, 239281, (.pock 2 [(13, 1, 1744, .small), (71, 1, 11432, .small)]))]))]),
    .comp 359, .skip 7, .comp 13381,
    .pr (.pock 2 [(87221, 1, 509494524, (.pock 5 [(7, 2, 44596, .small), (89, 1, 55562, .small)]))]),
    .skip 8, .pr (.pock 2 [(64433, 1, 192114296, (.pock 2 [(4027, 1, 59697, .small)]))]), .skip 1,
    .pr (.pock 2 [(206153, 1, 495703592, (.pock 2 [(73, 1, 8823, .small), (353, 1, 123627, .small)]))]),
    .skip 2, .comp 15913, .skip 3,
    .pr (.pock 2 [(73, 1, 103617584, .small), (977, 1, 775328577, .small)]), .skip 1,
    .pr (.pock 2 [(71, 1, 617923915, .small), (3463, 1, 757961332, .small)]),
    .pr (.pock 2 [(251, 1, 930793361, .small), (4051, 1, 171035277, .small)]), .skip 2, .comp 733,
    .skip 10, .comp 87751, .skip 2, .comp 523, .skip 5,
    .pr (.pock 2 [(34231, 1, 955157954, (.pock 2 [(7, 1, 8745, .small), (163, 1, 12456, .small)]))]),
    .skip 11, .comp 16069, .skip 9,
    .pr (.pock 2 [(214607, 1, 62247407, (.pock 2 [(15329, 1, 139600, (.pock 2 [(479, 1, 3904, .small)]))]))]),
    .skip 1, .pr (.pock 2 [(353, 1, 658251623, .small), (3607, 1, 10190594, .small)]), .comp 2521,
    .skip 4, .comp 223, .skip 8, .comp 9187, .comp 5827, .skip 11, .comp 10453, .skip 4, .comp 313,
    .skip 2, .comp 3931,
    .pr (.pock 2 [(12676121, 1, 587565748, (.pock 2 [(316903, 1, 1340034, (.pock 2 [(52817, 1, 145876, (.pock 2 [(3301, 1, 29382, .small)]))]))]))]),
    .skip 2, .pr (.pock 2 [(33809, 1, 818435985, (.pock 2 [(2113, 1, 8505, .small)]))]), .skip 1,
    .comp 3371, .comp 907, .skip 4,
    .pr (.pock 2 [(869551, 1, 744203695, (.pock 2 [(5, 2, 152430, .small), (17, 1, 119524, .small), (31, 1, 680237, .small)]))]),
    .skip 6, .comp 821, .skip 4, .comp 47297, .comp 16487, .skip 8, .comp 229409, .skip 1,
    .comp 719, .skip 2, .comp 661, .skip 2, .comp 251, .skip 6,
    .pr (.pock 2 [(49529, 1, 845357059, (.pock 2 [(41, 1, 14910, .small), (151, 1, 34407, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(23767729, 1, 21242302, (.pock 2 [(495161, 1, 827344, (.pock 2 [(12379, 1, 243045, (.pock 2 [(2063, 1, 393, .small)]))]))]))]),
    .skip 2, .pr (.pock 2 [(2333, 1, 914545058, .small), (3881, 1, 331999626, .small)]), .skip 1,
    .comp 16477, .skip 8,
    .pr (.pock 3 [(2, 2, 570425510, .small), (5, 1, 1061907121, .small), (3467, 1, 632170711, .small)])
    ]) rfl

theorem OMA.solution : OMA.R_oeis_a339185_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
