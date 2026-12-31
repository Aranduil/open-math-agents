import OMAReductions.R_oeis_a039650_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a039650_R1_H1_R1_H2_R1_H1

open OMA.S_oeis_a039650

lemma phiPlusOne_eq (n : ℕ) : phiPlusOne n = Nat.totient n + 1 := rfl

def divisorsLoop (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 =>
    let rest := divisorsLoop m d
    if m % (d + 1) = 0 then (d + 1) :: (m / (d + 1)) :: rest else rest

def divisorsFast (m : ℕ) : List ℕ :=
  divisorsLoop m 71

def noDivisorLoop (q : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => noDivisorLoop q (d + 1) && (decide (q ≤ d + 2) || (q % (d + 2) != 0))

def isPrimeFast (q : ℕ) : Bool :=
  decide (2 ≤ q) && noDivisorLoop q 71

def candPrimes (m : ℕ) : List ℕ :=
  (((divisorsFast m).filter (fun d => decide (2 ≤ d) && isPrimeFast (d + 1))).map (· + 1)).eraseDups

def oddInvPhiPow (fuel : ℕ) (f : ℕ → List ℕ) (q pow rem : ℕ) : List ℕ :=
  match fuel with
  | 0 => (f rem).map (pow * ·)
  | fuel' + 1 =>
    (f rem).map (pow * ·) ++
    if 3 ≤ q ∧ 0 < rem ∧ rem % q = 0 then
      oddInvPhiPow fuel' f q (pow * q) (rem / q)
    else []

def oddInvPhiAux : List ℕ → ℕ → List ℕ
  | [], m => if m = 1 then [1] else []
  | q :: qs, m =>
    oddInvPhiAux qs m ++
    if 3 ≤ q ∧ 0 < m ∧ m % (q - 1) = 0 then
      oddInvPhiPow 8 (oddInvPhiAux qs) q q (m / (q - 1))
    else []

def oddInvPhi (m : ℕ) : List ℕ :=
  oddInvPhiAux (candPrimes m) m

def stepPreimages (xs : List ℕ) : List ℕ :=
  (xs.flatMap (fun y => (oddInvPhi (y - 1)).filter (fun x => x != y))).eraseDups

def initPrimes : List ℕ :=
  [313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421, 433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593]

def checkLayers : ℕ → List ℕ → Bool
  | 0, xs => xs.isEmpty
  | n + 1, xs => xs.all (fun y => decide (y ≤ 5041)) && checkLayers n (stepPreimages xs)

lemma checkLayers_ok : checkLayers 7 initPrimes = true := by
  decide +kernel

lemma initPrimes_check :
    (List.range' 301 300).all (fun p => !(isPrimeFast p && decide (p % 4 = 1)) || decide (p ∈ initPrimes)) = true := by
  decide +kernel

lemma noDivisorLoop_of_prime {q : ℕ} (hq : q.Prime) : ∀ k, noDivisorLoop q k = true
  | 0 => rfl
  | 1 => rfl
  | d + 2 => by
    simp only [noDivisorLoop, noDivisorLoop_of_prime hq (d + 1), Bool.true_and]
    by_cases hle : q ≤ d + 2
    · simp [hle]
    · have hlt : d + 2 < q := by omega
      have hndvd : ¬ (d + 2 ∣ q) := by
        intro hd
        rcases hq.eq_one_or_self_of_dvd (d + 2) hd with h1 | h2 <;> omega
      have hmod : q % (d + 2) ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      simp [hle, hmod]

lemma isPrimeFast_of_prime {q : ℕ} (hq : q.Prime) : isPrimeFast q = true := by
  simp [isPrimeFast, hq.two_le, noDivisorLoop_of_prime hq]

lemma mem_initPrimes_of_prime (p : ℕ) (hlo : 300 < p) (hhi : p ≤ 600) (hp : p.Prime) (hmod : p % 4 = 1) :
    p ∈ initPrimes := by
  have hmem : p ∈ List.range' 301 300 := by
    rw [List.mem_range']
    refine ⟨p - 301, by omega, by omega⟩
  have hall := List.all_eq_true.mp initPrimes_check p hmem
  have hpf : isPrimeFast p = true := isPrimeFast_of_prime hp
  simpa [hpf, hmod] using hall

lemma mem_divisorsLoop_left {m d : ℕ} (hd1 : 1 ≤ d) (hdvd : d ∣ m) :
    ∀ k, d ≤ k → d ∈ divisorsLoop m k
  | 0, h => by omega
  | k + 1, h => by
    simp only [divisorsLoop]
    by_cases heq : d = k + 1
    · rw [heq] at hdvd ⊢
      have hmod : m % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod]
    · have hle : d ≤ k := by omega
      have ih := mem_divisorsLoop_left hd1 hdvd k hle
      split_ifs <;> simp [ih]

lemma mem_divisorsLoop_right {m d : ℕ} (hm : 0 < m) (hdvd : d ∣ m) :
    ∀ k, m / d ≤ k → d ∈ divisorsLoop m k
  | 0, h => by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    have hle : d ≤ m := Nat.le_of_dvd hm hdvd
    have hq : 1 ≤ m / d := Nat.div_pos hle hdpos
    omega
  | k + 1, h => by
    simp only [divisorsLoop]
    by_cases heq : m / d = k + 1
    · have hdvde : k + 1 ∣ m := by
        rw [← heq]
        exact Nat.div_dvd_of_dvd hdvd
      have hmod : m % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvde
      have hdiv : m / (k + 1) = d := by
        rw [← heq]
        exact Nat.div_div_self hdvd (Nat.ne_of_gt hm)
      simp [hmod, hdiv]
    · have hle : m / d ≤ k := by omega
      have ih := mem_divisorsLoop_right hm hdvd k hle
      split_ifs <;> simp [ih]

lemma mem_divisorsFast {m d : ℕ} (hm : 0 < m) (hmle : m ≤ 5041) (hdvd : d ∣ m) :
    d ∈ divisorsFast m := by
  have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm
  by_cases hle : d ≤ 71
  · exact mem_divisorsLoop_left hdpos hdvd 71 hle
  · have hqle : m / d ≤ 71 := by
      by_contra hq
      have h1 : 72 ≤ d := by omega
      have h2 : 72 ≤ m / d := by omega
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      nlinarith
    exact mem_divisorsLoop_right hm hdvd 71 hqle

lemma mem_oddInvPhiPow (f : ℕ → List ℕ) (q : ℕ) (hq : 3 ≤ q) :
    ∀ e fuel pow rem x, e ≤ fuel → 0 < rem → q ^ e ∣ rem → x ∈ f (rem / q ^ e) →
      pow * q ^ e * x ∈ oddInvPhiPow fuel f q pow rem
  | 0, fuel, pow, rem, x, _, _, _, hx => by
    simp only [pow_zero, Nat.div_one] at hx
    cases fuel with
    | zero =>
      simp only [oddInvPhiPow, pow_zero, mul_one, List.mem_map]
      exact ⟨x, hx, rfl⟩
    | succ fuel' =>
      simp only [oddInvPhiPow, pow_zero, mul_one, List.mem_append, List.mem_map]
      exact Or.inl ⟨x, hx, rfl⟩
  | e + 1, 0, _, _, _, hle, _, _, _ => by omega
  | e + 1, fuel' + 1, pow, rem, x, hle, hrem, hdvd, hx => by
    have hqdvd : q ∣ rem := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero e)) hdvd
    have hqmod : rem % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
    have hqle : q ≤ rem := Nat.le_of_dvd hrem hqdvd
    have hrem' : 0 < rem / q := Nat.div_pos hqle (by omega)
    have hdvd' : q ^ e ∣ rem / q := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : q * (q ^ e * c) = rem := by
        calc q * (q ^ e * c) = q ^ (e + 1) * c := by ring
          _ = rem := hc.symm
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    have hx' : x ∈ f ((rem / q) / q ^ e) := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have ih := mem_oddInvPhiPow f q hq e fuel' (pow * q) (rem / q) x (by omega) hrem' hdvd' hx'
    simp only [oddInvPhiPow, hq, hrem, hqmod, and_self, ↓reduceIte, List.mem_append]
    right
    have heq : pow * q ^ (e + 1) * x = pow * q * q ^ e * x := by ring
    rw [heq]
    exact ih

lemma mem_oddInvPhiAux : ∀ qs n m, Odd n → Nat.totient n = m → m ≤ 5041 →
    (∀ q, q.Prime → q ∣ n → q ∈ qs) → n ∈ oddInvPhiAux qs m
  | [], n, m, hodd, htot, _, hall => by
    have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
    have hn1 : n = 1 := by
      by_contra h1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (hall q hqp hqd) (by simp)
    subst hn1
    have hm1 : m = 1 := by simpa using htot.symm
    subst hm1
    simp [oddInvPhiAux]
  | q :: qs, n, m, hodd, htot, hmle, hall => by
    simp only [oddInvPhiAux, List.mem_append]
    by_cases hqn : q.Prime ∧ q ∣ n
    · rcases hqn with ⟨hqp, hqd⟩
      have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
      have hqodd : Odd q := hodd.of_dvd_nat hqd
      have hq3 : 3 ≤ q := by
        have h2 := hqp.two_le
        rcases hqodd with ⟨t, ht⟩
        omega
      set a := n.factorization q
      have ha_pos : 1 ≤ a := (hqp.dvd_iff_one_le_factorization hn0).mp hqd
      obtain ⟨e, he⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
      set r := n / q ^ a
      have hpow_dvd : q ^ a ∣ n := Nat.ordProj_dvd n q
      have hnr : q ^ a * r = n := Nat.mul_div_cancel' hpow_dvd
      have hcop : Nat.Coprime (q ^ a) r := (Nat.coprime_ordCompl hqp hn0).pow_left a
      have hrodd : Odd r := hodd.of_dvd_nat ⟨q ^ a, by linarith⟩
      have hr0 : 0 < r := by
        by_contra h0
        have : r = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnr
        exact hn0 hnr.symm
      have hqnr : ¬ (q ∣ r) := by
        intro hqr
        have h1 : q ∣ Nat.gcd (q ^ a) r := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqr
        rw [hcop.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hall_r : ∀ p, p.Prime → p ∣ r → p ∈ qs := by
        intro p hpp hpd
        have hpn : p ∣ n := dvd_trans hpd ⟨q ^ a, by linarith⟩
        have hpmem := hall p hpp hpn
        simp only [List.mem_cons] at hpmem
        rcases hpmem with rfl | hmem
        · exact absurd hpd hqnr
        · exact hmem
      have htot_eq : m = q ^ e * (q - 1) * Nat.totient r := by
        rw [← htot, ← hnr, Nat.totient_mul hcop, Nat.totient_prime_pow hqp (by omega), he]
        simp
      have hrtot_pos : 0 < Nat.totient r := Nat.totient_pos.mpr hr0
      have hmpos : 0 < m := by
        rw [htot_eq]
        have : 0 < q ^ e := pow_pos (by omega) e
        have : 0 < q - 1 := by omega
        positivity
      have htot_r_le : Nat.totient r ≤ 5041 := by
        have h1 : 1 ≤ q ^ e * (q - 1) := by
          have : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
          have : 1 ≤ q - 1 := by omega
          nlinarith
        nlinarith
      have hqdvd_m : q - 1 ∣ m := ⟨q ^ e * Nat.totient r, by rw [htot_eq]; ring⟩
      have hqmod_m : m % (q - 1) = 0 := Nat.mod_eq_zero_of_dvd hqdvd_m
      have hrem_eq : m / (q - 1) = q ^ e * Nat.totient r := by
        have hmul : (q - 1) * (q ^ e * Nat.totient r) = m := by rw [htot_eq]; ring
        rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      have hrem_pos : 0 < m / (q - 1) := by
        rw [hrem_eq]
        have : 0 < q ^ e := pow_pos (by omega) e
        positivity
      have hqe_dvd : q ^ e ∣ m / (q - 1) := ⟨Nat.totient r, hrem_eq⟩
      have hrem_div : (m / (q - 1)) / q ^ e = Nat.totient r := by
        rw [hrem_eq, Nat.mul_div_cancel_left _ (pow_pos (by omega) e)]
      have he_le : e ≤ 8 := by
        by_contra hgt
        have h9 : 9 ≤ e := by omega
        have hpow9 : 3 ^ 9 ≤ q ^ e := by
          calc 3 ^ 9 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) h9
            _ ≤ q ^ e := Nat.pow_le_pow_left (by omega) e
        have : 3 ^ 9 = 19683 := by norm_num
        have : 1 ≤ q - 1 := by omega
        have : 1 ≤ Nat.totient r := hrtot_pos
        nlinarith
      have ihr : r ∈ oddInvPhiAux qs (Nat.totient r) := by
        exact mem_oddInvPhiAux qs r (Nat.totient r) hrodd rfl htot_r_le hall_r
      have hpow_mem := mem_oddInvPhiPow (oddInvPhiAux qs) q hq3 e 8 q (m / (q - 1)) r he_le hrem_pos hqe_dvd (by rwa [hrem_div])
      right
      simp only [hq3, hmpos, hqmod_m, and_self, ↓reduceIte]
      have hneq : n = q * q ^ e * r := by
        rw [← hnr, he]
        ring
      rw [hneq]
      exact hpow_mem
    · left
      apply mem_oddInvPhiAux qs n m hodd htot hmle
      intro p hpp hpd
      have hpmem := hall p hpp hpd
      simp only [List.mem_cons] at hpmem
      rcases hpmem with rfl | hmem
      · exact absurd ⟨hpp, hpd⟩ hqn
      · exact hmem

lemma mem_oddInvPhi {n m : ℕ} (hodd : Odd n) (htot : Nat.totient n = m) (hm : 0 < m) (hmle : m ≤ 5041) :
    n ∈ oddInvPhi m := by
  apply mem_oddInvPhiAux (candPrimes m) n m hodd htot hmle
  intro q hqp hqd
  have hqodd : Odd q := hodd.of_dvd_nat hqd
  have hq3 : 3 ≤ q := by
    have h2 := hqp.two_le
    rcases hqodd with ⟨t, ht⟩
    omega
  have hqm : q - 1 ∣ m := by
    rw [← htot, ← Nat.totient_prime hqp]
    exact Nat.totient_dvd_of_dvd hqd
  have hd_mem : q - 1 ∈ divisorsFast m := mem_divisorsFast hm hmle hqm
  have hq_pf : isPrimeFast ((q - 1) + 1) = true := by
    have : q - 1 + 1 = q := by omega
    rw [this]
    exact isPrimeFast_of_prime hqp
  simp only [candPrimes, List.mem_eraseDups, List.mem_map, List.mem_filter]
  refine ⟨q - 1, ⟨hd_mem, ?_⟩, by omega⟩
  simp [hq_pf]
  omega

lemma checkLayers_spec : ∀ d xs, checkLayers d xs = true →
    ∀ k n, d ≤ k →
      (∀ j ≤ k, Odd ((phiPlusOne^[j]) n) ∧ 3 ≤ (phiPlusOne^[j]) n) →
      (∀ j < k, (phiPlusOne^[j]) n ≠ (phiPlusOne^[j + 1]) n) →
      (phiPlusOne^[k]) n ∈ xs → False
  | 0, xs, hchk, _, _, _, _, _, hmem => by
    simp only [checkLayers, List.isEmpty_iff] at hchk
    rw [hchk] at hmem
    simp at hmem
  | d + 1, xs, hchk, k, n, hdk, hstate, hne, hmem => by
    simp only [checkLayers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hle, hnext⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set y := (phiPlusOne^[k' + 1]) n
    set x := (phiPlusOne^[k']) n
    have hyle : y ≤ 5041 := hle y hmem
    have hy_eq : y = Nat.totient x + 1 := by
      change (phiPlusOne^[k' + 1]) n = phiPlusOne ((phiPlusOne^[k']) n)
      exact Function.iterate_succ_apply' phiPlusOne k' n
    have hx_state := hstate k' (by omega)
    have htot_eq : Nat.totient x = y - 1 := by omega
    have htot_pos : 0 < y - 1 := by
      rw [← htot_eq]
      exact Nat.totient_pos.mpr (by omega)
    have htot_le : y - 1 ≤ 5041 := by omega
    have hx_inv : x ∈ oddInvPhi (y - 1) := mem_oddInvPhi hx_state.1 htot_eq htot_pos htot_le
    have hxy : x ≠ y := hne k' (by omega)
    have hx_step : x ∈ stepPreimages xs := by
      simp only [stepPreimages, List.mem_eraseDups, List.mem_flatMap, List.mem_filter]
      refine ⟨y, hmem, hx_inv, ?_⟩
      simp [hxy]
    exact checkLayers_spec d (stepPreimages xs) hnext k' n (by omega)
      (fun j hj => hstate j (by omega))
      (fun j hj => hne j (by omega))
      hx_step

lemma iterate_two_eq (m : ℕ) : (phiPlusOne^[m]) 2 = 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

lemma iterate_odd_ge_three (n k p : ℕ) (hp : 3 ≤ p) (hodd : Odd n) (hk : (phiPlusOne^[k]) n = p) :
    ∀ j ≤ k, Odd ((phiPlusOne^[j]) n) ∧ 3 ≤ (phiPlusOne^[j]) n := by
  have hne1 : ∀ j ≤ k, (phiPlusOne^[j]) n ≠ 1 := by
    intro j hj h1
    rcases eq_or_lt_of_le hj with rfl | hlt
    · omega
    · obtain ⟨m, hm⟩ : ∃ m, k = (j + 1) + m := ⟨k - (j + 1), by omega⟩
      have h2 : (phiPlusOne^[j + 1]) n = 2 := by
        rw [Function.iterate_succ_apply', h1]
        rfl
      have hk2 : (phiPlusOne^[k]) n = 2 := by
        rw [hm, add_comm, Function.iterate_add_apply, h2, iterate_two_eq]
      omega
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 : (phiPlusOne^[0]) n = n := rfl
    rw [h0]
    have h1 := hne1 0 hj
    rw [h0] at h1
    rcases hodd with ⟨t, ht⟩
    exact ⟨⟨t, ht⟩, by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨hodd_j, hge_j⟩ := ih (by omega)
    have heven : Even (Nat.totient ((phiPlusOne^[j]) n)) := Nat.totient_even (by omega)
    have hodd_succ : Odd ((phiPlusOne^[j + 1]) n) := by
      rw [Function.iterate_succ_apply', phiPlusOne_eq]
      exact heven.add_one
    have h1 := hne1 (j + 1) hj
    rcases hodd_succ with ⟨t, ht⟩
    exact ⟨⟨t, ht⟩, by omega⟩

lemma iterate_ne_succ (n k p : ℕ) (hk : (phiPlusOne^[k]) n = p)
    (hmin : ∀ j < k, (phiPlusOne^[j]) n ≠ p) :
    ∀ j < k, (phiPlusOne^[j]) n ≠ (phiPlusOne^[j + 1]) n := by
  intro j hj heq
  have hfix : phiPlusOne ((phiPlusOne^[j]) n) = (phiPlusOne^[j]) n := by
    rw [← Function.iterate_succ_apply' phiPlusOne j n]
    exact heq.symm
  have hiter : ∀ m, (phiPlusOne^[m]) ((phiPlusOne^[j]) n) = (phiPlusOne^[j]) n := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hkj : (phiPlusOne^[k]) n = (phiPlusOne^[j]) n := by
    have hsub : k - j + j = k := Nat.sub_add_cancel (by omega)
    rw [← hsub, Function.iterate_add_apply, hiter]
  exact hmin j hj (hkj.symm.trans hk)

end OMA.P_oeis_a039650_R1_H1_R1_H2_R1_H1

open OMA.P_oeis_a039650_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a039650_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a039650_R1_H1_R1_H2_R1.H1
  intro p hlo hhi hp hmod _
  refine ⟨6, ?_⟩
  intro n k hodd hk hmin
  by_contra hlt
  have h7 : 7 ≤ k := by omega
  have hp_mem : p ∈ initPrimes := mem_initPrimes_of_prime p hlo hhi hp hmod
  have hstate := iterate_odd_ge_three n k p (by omega) hodd hk
  have hne := iterate_ne_succ n k p hk hmin
  exact checkLayers_spec 7 initPrimes checkLayers_ok k n h7 hstate hne (hk ▸ hp_mem)
