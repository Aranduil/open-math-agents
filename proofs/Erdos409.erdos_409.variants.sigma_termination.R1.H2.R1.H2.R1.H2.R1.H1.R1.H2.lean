import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.P_Erdos409_t5

open Finset Function

private def f (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 1

private def Bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ i : ℕ, f^[i] n ≤ B

private theorem f_prime {p : ℕ} (hp : p.Prime) : f p = p := by
  simp only [f, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private theorem bounded_of_fixed {n : ℕ} (h : f n = n) : Bounded n := by
  refine ⟨n, fun i => ?_⟩
  have hfix : ∀ k, f^[k] n = n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  rw [hfix i]

private theorem bounded_of_step {n : ℕ} (h : Bounded (f n)) : Bounded n := by
  rcases h with ⟨B, hB⟩
  refine ⟨max n B, fun i => ?_⟩
  cases i with
  | zero => exact le_max_left _ _
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact le_trans (hB j) (le_max_right _ _)

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDivFrom p fuel (d + 1)

private theorem noDivFrom_spec (p fuel d : ℕ) (h : noDivFrom p fuel d = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    split_ifs at h with hgt hmod
    · intro k hk1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hk2 hsq hdvd
      by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at hmod
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private theorem small_prime (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 2000)
    (hnd : noDivFrom p 45 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 45 := by nlinarith
  exact noDivFrom_spec p 45 2 hnd p.minFac hm2 hmlt hmsq hmdvd

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux m fuel ((base * base) % m) (exp / 2) acc'

private def powMod (a e m : ℕ) : ℕ :=
  powModAux m 28 (a % m) e (1 % m)

private theorem powModAux_lt (m fuel base exp acc : ℕ) (hm : 0 < m) (hacc : acc < m) :
    powModAux m fuel base exp acc < m := by
  induction fuel generalizing base exp acc with
  | zero => exact hacc
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs with h0 h1
    · exact hacc
    · exact ih _ _ _ (Nat.mod_lt _ hm)
    · exact ih _ _ _ hacc

private theorem powModAux_zmod (m fuel base exp acc : ℕ) (hexp : exp < 2 ^ fuel) :
    ((powModAux m fuel base exp acc : ℕ) : ZMod m) =
      (acc : ZMod m) * (base : ZMod m) ^ exp := by
  induction fuel generalizing base exp acc with
  | zero =>
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux]
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs with h0 h1
    · simp only [beq_iff_eq] at h0
      subst h0
      simp
    · simp only [beq_iff_eq] at h1
      have hexp2 : exp / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hexp2]
      rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      have hsplit : exp = 2 * (exp / 2) + 1 := by omega
      conv_rhs => rw [hsplit, pow_succ, pow_mul, sq]
      ring
    · simp only [beq_iff_eq] at h1
      have hexp2 : exp / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hexp2]
      rw [ZMod.natCast_mod]
      push_cast
      have hsplit : exp = 2 * (exp / 2) := by omega
      conv_rhs => rw [hsplit, pow_mul, sq]

private theorem powMod_zmod (a e m : ℕ) (he : e < 2 ^ 28) :
    ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  simp only [powMod]
  rw [powModAux_zmod m 28 (a % m) e (1 % m) he]
  rw [ZMod.natCast_mod, ZMod.natCast_mod]
  simp

private theorem powMod_lt (a e m : ℕ) (hm : 0 < m) : powMod a e m < m :=
  powModAux_lt m 28 (a % m) e (1 % m) hm (Nat.mod_lt _ hm)

private inductive PrimCert : Type
  | small (p : ℕ) : PrimCert
  | lucas (p a : ℕ) (fac : List (PrimCert × ℕ)) : PrimCert

private def PrimCert.val : PrimCert → ℕ
  | .small p => p
  | .lucas p _ _ => p

private def prodCertFac : List (PrimCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: tl => c.val ^ e * prodCertFac tl

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * sigmaPow p e

private def sigmaCertFac : List (PrimCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: tl => sigmaPow c.val e * sigmaCertFac tl

private def PrimCert.ok : ℕ → PrimCert → Bool
  | 0, _ => false
  | _, .small p => 2 ≤ p && p < 2000 && noDivFrom p 45 2
  | fuel + 1, .lucas p a fac =>
    2 ≤ p && p < 67108864 &&
    powMod a (p - 1) p == 1 &&
    prodCertFac fac == p - 1 &&
    fac.all fun ce => 1 ≤ ce.2 && ce.1.ok fuel && powMod a ((p - 1) / ce.1.val) p != 1

private theorem prime_dvd_prodCertFac {q : ℕ} (hq : q.Prime) (fac : List (PrimCert × ℕ))
    (hall : ∀ ce ∈ fac, ce.1.val.Prime) (hdvd : q ∣ prodCertFac fac) :
    ∃ ce ∈ fac, q = ce.1.val := by
  induction fac with
  | nil =>
    simp only [prodCertFac] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | cons ce tl ih =>
    simp only [prodCertFac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hd1 : q ∣ ce.1.val := hq.dvd_of_dvd_pow h1
      have hcp : ce.1.val.Prime := hall ce (List.mem_cons_self ..)
      rcases hcp.eq_one_or_self_of_dvd q hd1 with hq1 | hqeq
      · exact absurd hq1 hq.ne_one
      · exact ⟨ce, List.mem_cons_self .., hqeq⟩
    · rcases ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h2 with ⟨x, hx, hxq⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

private theorem PrimCert.ok_prime (fuel : ℕ) (c : PrimCert) (h : c.ok fuel = true) :
    c.val.Prime := by
  induction fuel generalizing c with
  | zero => simp [PrimCert.ok] at h
  | succ fuel ih =>
    cases c with
    | small p =>
      simp only [PrimCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact small_prime p h.1.1 h.1.2 h.2
    | lucas p a fac =>
      simp only [PrimCert.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, hplt⟩, hpow1⟩, hprod⟩, hall⟩
      have : NeZero p := ⟨by omega⟩
      apply lucas_primality p (a : ZMod p)
      · rw [← powMod_zmod a (p - 1) p (by omega), hpow1]
        simp
      · intro q hq hdvd
        have hprimes : ∀ ce ∈ fac, ce.1.val.Prime := fun ce hce =>
          ih ce.1 (hall ce hce).1.2
        rw [← hprod] at hdvd
        rcases prime_dvd_prodCertFac hq fac hprimes hdvd with ⟨ce, hce, rfl⟩
        have hne : powMod a ((p - 1) / ce.1.val) p ≠ 1 := (hall ce hce).2
        intro hEq
        have heq_cast : ((powMod a ((p - 1) / ce.1.val) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [powMod_zmod a ((p - 1) / ce.1.val) p (by
            have : (p - 1) / ce.1.val ≤ p - 1 := Nat.div_le_self _ _
            omega)]
          simpa using hEq
        have hval := congrArg ZMod.val heq_cast
        rw [ZMod.val_natCast_of_lt (powMod_lt a _ p (by omega)),
            ZMod.val_natCast_of_lt (by omega)] at hval
        exact hne hval

private theorem sum_divisors_prime_pow (p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPow p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih =>
    rw [Finset.sum_range_succ', pow_zero, sigmaPow, ← ih]
    have hmul : ∑ x ∈ Finset.range (e + 1), p ^ (x + 1) =
        p * ∑ x ∈ Finset.range (e + 1), p ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
    rw [hmul, add_comm]

private def checkSortedFac : ℕ → List (PrimCert × ℕ) → Bool
  | _, [] => true
  | prev, (c, e) :: tl =>
    prev < c.val && 1 ≤ e && c.ok 12 && checkSortedFac c.val tl

private theorem checkSortedFac_gt (prev : ℕ) (fac : List (PrimCert × ℕ))
    (h : checkSortedFac prev fac = true) :
    ∀ ce ∈ fac, prev < ce.1.val ∧ ce.1.val.Prime := by
  induction fac generalizing prev with
  | nil => intro ce hce; simp at hce
  | cons ce tl ih =>
    simp only [checkSortedFac, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hlt, _⟩, hok⟩, htl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hlt, PrimCert.ok_prime 12 _ hok⟩
    · have := ih ce.1.val htl x hx'
      exact ⟨lt_trans hlt this.1, this.2⟩

private theorem coprime_prodCertFac (p : ℕ) (hp : p.Prime) (fac : List (PrimCert × ℕ))
    (hgt : ∀ ce ∈ fac, p < ce.1.val ∧ ce.1.val.Prime) :
    Nat.Coprime p (prodCertFac fac) := by
  induction fac with
  | nil => simp [prodCertFac]
  | cons ce tl ih =>
    simp only [prodCertFac]
    have h1 := hgt ce (List.mem_cons_self ..)
    have hcop_p : Nat.Coprime p ce.1.val :=
      (Nat.coprime_primes hp h1.2).mpr (ne_of_lt h1.1)
    exact (hcop_p.pow_right ce.2).mul_right (ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx)))

private theorem sum_divisors_prodCertFac (prev : ℕ) (fac : List (PrimCert × ℕ))
    (h : checkSortedFac prev fac = true) :
    ∑ d ∈ (prodCertFac fac).divisors, d = sigmaCertFac fac := by
  induction fac generalizing prev with
  | nil => simp [prodCertFac, sigmaCertFac]
  | cons ce tl ih =>
    simp only [checkSortedFac, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hok⟩, htl⟩
    have hp : ce.1.val.Prime := PrimCert.ok_prime 12 _ hok
    have hcop : Nat.Coprime (ce.1.val ^ ce.2) (prodCertFac tl) :=
      (coprime_prodCertFac ce.1.val hp tl (checkSortedFac_gt ce.1.val tl htl)).pow_left ce.2
    simp only [prodCertFac, sigmaCertFac]
    have hmul : ∑ d ∈ (ce.1.val ^ ce.2 * prodCertFac tl).divisors, d =
        (∑ d ∈ (ce.1.val ^ ce.2).divisors, d) * (∑ d ∈ (prodCertFac tl).divisors, d) := by
      have h1 : ∀ x : ℕ, ∑ d ∈ x.divisors, d = ArithmeticFunction.sigma 1 x := fun x => by
        simp [ArithmeticFunction.sigma_apply]
      rw [h1, h1, h1]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul, sum_divisors_prime_pow ce.1.val ce.2 hp, ih ce.1.val htl]

private inductive TrajCert : Type
  | prime (c : PrimCert) : TrajCert
  | step (fac : List (PrimCert × ℕ)) (next : TrajCert) : TrajCert

private def TrajCert.ok : ℕ → TrajCert → Bool
  | n, .prime c => c.val == n && c.ok 12
  | n, .step fac next =>
    checkSortedFac 0 fac && prodCertFac fac == n && next.ok (sigmaCertFac fac - 1)

private theorem TrajCert.ok_bounded (n : ℕ) (t : TrajCert) (h : t.ok n = true) : Bounded n := by
  induction t generalizing n with
  | prime c =>
    simp only [TrajCert.ok, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]
    exact bounded_of_fixed (f_prime (PrimCert.ok_prime 12 c h.2))
  | step fac next ih =>
    simp only [TrajCert.ok, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hs, hprod⟩, hnext⟩
    have hfn : f n = sigmaCertFac fac - 1 := by
      simp only [f, ← hprod, sum_divisors_prodCertFac 0 fac hs]
    apply bounded_of_step
    rw [hfn]
    exact ih (sigmaCertFac fac - 1) hnext

private def startVal (m : ℕ) : ℕ := m ^ 2

private def checkList (step : ℕ) : ℕ → List TrajCert → Bool
  | _, [] => true
  | m, t :: tl => t.ok (startVal m) && checkList step (m + step) tl

private theorem checkList_bounded (step m0 : ℕ) (l : List TrajCert)
    (h : checkList step m0 l = true) :
    ∀ k < l.length, Bounded (startVal (m0 + k * step)) := by
  induction l generalizing m0 with
  | nil => intro k hk; simp at hk
  | cons t tl ih =>
    simp only [checkList, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      simp only [zero_mul, add_zero]
      exact TrajCert.ok_bounded _ t h.1
    | succ k =>
      have hk' : k < tl.length := by simpa using hk
      have hres := ih (m0 + step) h.2 k hk'
      have heq : m0 + step + k * step = m0 + (k + 1) * step := by ring
      rwa [heq] at hres

private def certs0 : List TrajCert := [
  (.step [((.small 2), 4), ((.small 113), 2)] (.step [((.small 2), 2), ((.small 3), 1), ((.small 23), 1), ((.small 1447), 1)] (.step [((.small 5), 1), ((.small 71), 1), ((.lucas 2741 2 [((.small 2), 2), ((.small 5), 1), ((.small 137), 1)]), 1)] (.step [((.small 17), 1), ((.small 59), 1), ((.small 1181), 1)] (.step [((.small 317), 1), ((.lucas 4027 3 [((.small 2), 1), ((.small 3), 1), ((.small 11), 1), ((.small 61), 1)]), 1)] (.step [((.small 13), 1), ((.small 37), 1), ((.lucas 2663 5 [((.small 2), 1), ((.small 11), 3)]), 1)] (.step [((.small 13), 1), ((.small 41), 1), ((.lucas 2659 2 [((.small 2), 1), ((.small 3), 1), ((.small 443), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 142189 2 [((.small 2), 2), ((.small 3), 1), ((.small 17), 2), ((.small 41), 1)]), 1)] (.step [((.small 229), 1), ((.lucas 7451 2 [((.small 2), 1), ((.small 5), 2), ((.small 149), 1)]), 1)] (.step [((.small 13), 1), ((.small 31), 1), ((.lucas 4253 2 [((.small 2), 2), ((.small 1063), 1)]), 1)] (.prime (.lucas 1905791 17 [((.small 2), 1), ((.small 5), 1), ((.lucas 190579 2 [((.small 2), 1), ((.small 3), 1), ((.small 23), 1), ((.small 1381), 1)]), 1)])))))))))))),
  (.step [((.small 2), 2), ((.small 227), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.lucas 60383 5 [((.small 2), 1), ((.small 7), 1), ((.small 19), 1), ((.small 227), 1)]), 1)] (.step [((.small 13), 1), ((.small 139), 1), ((.small 401), 1)] (.step [((.small 11), 1), ((.small 83), 1), ((.small 863), 1)] (.prime (.lucas 870911 13 [((.small 2), 1), ((.small 5), 1), ((.small 17), 1), ((.small 47), 1), ((.small 109), 1)])))))),
  (.step [((.small 2), 6), ((.small 3), 2), ((.small 19), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.lucas 62903 5 [((.small 2), 1), ((.small 7), 1), ((.lucas 4493 2 [((.small 2), 2), ((.small 1123), 1)]), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 161753 3 [((.small 2), 3), ((.lucas 20219 2 [((.small 2), 1), ((.small 11), 1), ((.small 919), 1)]), 1)]), 1)] (.prime (.lucas 1294031 7 [((.small 2), 1), ((.small 5), 1), ((.lucas 129403 2 [((.small 2), 1), ((.small 3), 2), ((.small 7), 1), ((.small 13), 1), ((.small 79), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 229), 2)] (.step [((.small 2), 3), ((.small 17), 1), ((.lucas 2711 7 [((.small 2), 1), ((.small 5), 1), ((.small 271), 1)]), 1)] (.prime (.lucas 732239 14 [((.small 2), 1), ((.small 13), 1), ((.lucas 28163 2 [((.small 2), 1), ((.lucas 14081 3 [((.small 2), 8), ((.small 5), 1), ((.small 11), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 4), ((.small 5), 2), ((.small 23), 2)] (.step [((.small 2), 3), ((.small 3), 2), ((.small 11), 2), ((.small 61), 1)] (.step [((.small 11), 2), ((.small 97), 1), ((.small 137), 1)] (.step [((.small 769), 1), ((.lucas 2339 2 [((.small 2), 1), ((.small 7), 1), ((.small 167), 1)]), 1)] (.step [((.small 29), 1), ((.lucas 62131 2 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 19), 1), ((.small 109), 1)]), 1)] (.step [((.small 701), 1), ((.lucas 2659 2 [((.small 2), 1), ((.small 3), 1), ((.small 443), 1)]), 1)] (.prime (.lucas 1867319 17 [((.small 2), 1), ((.small 43), 1), ((.lucas 21713 3 [((.small 2), 4), ((.small 23), 1), ((.small 59), 1)]), 1)])))))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 7), 2), ((.small 11), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.small 149), 1), ((.small 463), 1)] (.prime (.lucas 1252799 7 [((.small 2), 1), ((.small 17), 1), ((.lucas 36847 3 [((.small 2), 1), ((.small 3), 2), ((.small 23), 1), ((.small 89), 1)]), 1)])))),
  (.step [((.small 2), 8), ((.small 29), 2)] (.step [((.small 2), 3), ((.small 3), 1), ((.small 5), 1), ((.lucas 3709 2 [((.small 2), 2), ((.small 3), 2), ((.small 103), 1)]), 1)] (.step [((.small 47), 1), ((.small 157), 1), ((.small 181), 1)] (.step [((.small 367), 1), ((.lucas 3761 3 [((.small 2), 4), ((.small 5), 1), ((.small 47), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 276883 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 46147 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 7691 2 [((.small 2), 1), ((.small 5), 1), ((.small 769), 1)]), 1)]), 1)]), 1)] (.step [((.small 7), 1), ((.small 19), 1), ((.lucas 12491 2 [((.small 2), 1), ((.small 5), 1), ((.small 1249), 1)]), 1)] (.step [((.small 829), 1), ((.lucas 2411 6 [((.small 2), 1), ((.small 5), 1), ((.small 241), 1)]), 1)] (.step [((.small 37), 1), ((.small 61), 1), ((.small 887), 1)] (.step [((.small 137), 1), ((.lucas 15271 11 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 509), 1)]), 1)] (.step [((.small 5), 1), ((.small 31), 1), ((.lucas 13597 5 [((.small 2), 2), ((.small 3), 1), ((.small 11), 1), ((.small 103), 1)]), 1)] (.step [((.small 5), 1), ((.small 89), 1), ((.lucas 5867 5 [((.small 2), 1), ((.small 7), 1), ((.small 419), 1)]), 1)] (.prime (.lucas 3168719 11 [((.small 2), 1), ((.small 7), 1), ((.lucas 226337 3 [((.small 2), 5), ((.small 11), 1), ((.small 643), 1)]), 1)]))))))))))))),
  (.step [((.small 2), 2), ((.small 233), 2)] (.step [((.small 2), 2), ((.small 3), 1), ((.small 5), 1), ((.lucas 6361 19 [((.small 2), 3), ((.small 3), 1), ((.small 5), 1), ((.small 53), 1)]), 1)] (.step [((.small 5), 1), ((.small 11), 1), ((.lucas 19433 3 [((.small 2), 3), ((.small 7), 1), ((.small 347), 1)]), 1)] (.step [((.small 31), 1), ((.lucas 45137 3 [((.small 2), 4), ((.small 7), 1), ((.small 13), 1), ((.small 31), 1)]), 1)] (.step [((.small 5), 1), ((.small 7), 1), ((.lucas 41269 2 [((.small 2), 2), ((.small 3), 1), ((.small 19), 1), ((.small 181), 1)]), 1)] (.step [((.small 17), 1), ((.small 19), 1), ((.lucas 6133 5 [((.small 2), 2), ((.small 3), 1), ((.small 7), 1), ((.small 73), 1)]), 1)] (.step [((.small 11), 1), ((.small 367), 1), ((.small 547), 1)] (.step [((.small 11), 1), ((.small 17), 1), ((.lucas 12941 2 [((.small 2), 2), ((.small 5), 1), ((.small 647), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 399353 3 [((.small 2), 3), ((.lucas 49919 7 [((.small 2), 1), ((.small 11), 1), ((.lucas 2269 2 [((.small 2), 2), ((.small 3), 4), ((.small 7), 1)]), 1)]), 1)]), 1)] (.step [((.small 19), 1), ((.small 181), 1), ((.small 929), 1)] (.step [((.small 29), 1), ((.lucas 116731 3 [((.small 2), 1), ((.small 3), 2), ((.small 5), 1), ((.small 1297), 1)]), 1)] (.step [((.small 727), 1), ((.lucas 4817 3 [((.small 2), 4), ((.small 7), 1), ((.small 43), 1)]), 1)] (.step [((.small 293), 1), ((.lucas 11971 10 [((.small 2), 1), ((.small 3), 2), ((.small 5), 1), ((.small 7), 1), ((.small 19), 1)]), 1)] (.prime (.lucas 3519767 5 [((.small 2), 1), ((.small 79), 1), ((.lucas 22277 2 [((.small 2), 2), ((.lucas 5569 13 [((.small 2), 6), ((.small 3), 1), ((.small 29), 1)]), 1)]), 1)]))))))))))))))),
  (.step [((.small 2), 4), ((.small 3), 4), ((.small 13), 2)] (.step [((.small 2), 5), ((.small 19), 1), ((.small 1129), 1)] (.step [((.small 13), 1), ((.small 31), 1), ((.lucas 3533 2 [((.small 2), 2), ((.small 883), 1)]), 1)] (.step [((.small 13), 1), ((.lucas 121787 2 [((.small 2), 1), ((.small 7), 1), ((.lucas 8699 2 [((.small 2), 1), ((.lucas 4349 2 [((.small 2), 2), ((.small 1087), 1)]), 1)]), 1)]), 1)] (.step [((.small 31), 1), ((.lucas 55001 3 [((.small 2), 3), ((.small 5), 4), ((.small 11), 1)]), 1)] (.step [((.small 1213), 1), ((.small 1451), 1)] (.step [((.small 53), 1), ((.small 79), 1), ((.small 421), 1)] (.step [((.small 199), 1), ((.lucas 9161 3 [((.small 2), 3), ((.small 5), 1), ((.small 229), 1)]), 1)] (.step [((.small 109), 1), ((.lucas 16811 7 [((.small 2), 1), ((.small 5), 1), ((.small 41), 2)]), 1)] (.prime (.lucas 1849319 19 [((.small 2), 1), ((.lucas 924659 2 [((.small 2), 1), ((.small 7), 1), ((.lucas 66047 5 [((.small 2), 1), ((.lucas 33023 5 [((.small 2), 1), ((.small 11), 1), ((.small 19), 1), ((.small 79), 1)]), 1)]), 1)]), 1)]))))))))))),
  (.step [((.small 2), 2), ((.small 5), 2), ((.small 47), 2)] (.step [((.small 2), 3), ((.small 3), 1), ((.lucas 20407 5 [((.small 2), 1), ((.small 3), 1), ((.small 19), 1), ((.small 179), 1)]), 1)] (.prime (.lucas 1224479 7 [((.small 2), 1), ((.small 37), 1), ((.lucas 16547 2 [((.small 2), 1), ((.lucas 8273 3 [((.small 2), 4), ((.small 11), 1), ((.small 47), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 6), ((.small 59), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 241), 1), ((.small 311), 1)] (.step [((.small 29), 1), ((.small 157), 1), ((.small 199), 1)] (.step [((.small 13), 1), ((.lucas 72923 2 [((.small 2), 1), ((.small 19), 2), ((.small 101), 1)]), 1)] (.step [((.small 5), 1), ((.small 17), 1), ((.lucas 12011 2 [((.small 2), 1), ((.small 5), 1), ((.small 1201), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 259459 7 [((.small 2), 1), ((.small 3), 1), ((.small 83), 1), ((.small 521), 1)]), 1)] (.prime (.lucas 1556759 7 [((.small 2), 1), ((.small 7), 1), ((.small 17), 1), ((.small 31), 1), ((.small 211), 1)])))))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 79), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.small 97), 1), ((.small 593), 1)] (.step [((.small 5), 1), ((.lucas 209563 26 [((.small 2), 1), ((.small 3), 1), ((.small 53), 1), ((.small 659), 1)]), 1)] (.step [((.small 373), 1), ((.lucas 3371 2 [((.small 2), 1), ((.small 5), 1), ((.small 337), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 180161 3 [((.small 2), 6), ((.small 5), 1), ((.small 563), 1)]), 1)] (.step [((.small 5), 1), ((.small 23), 1), ((.small 83), 1), ((.small 151), 1)] (.prime (.lucas 1838591 17 [((.small 2), 1), ((.small 5), 1), ((.small 13), 1), ((.lucas 14143 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 2357 2 [((.small 2), 2), ((.small 19), 1), ((.small 31), 1)]), 1)]), 1)])))))))),
  (.step [((.small 2), 4), ((.small 7), 2), ((.small 17), 2)] (.step [((.small 2), 2), ((.lucas 135617 3 [((.small 2), 6), ((.small 13), 1), ((.small 163), 1)]), 1)] (.step [((.small 5), 2), ((.small 13), 1), ((.small 23), 1), ((.small 127), 1)] (.step [((.small 953), 1), ((.small 1399), 1)] (.step [((.small 47), 1), ((.small 157), 1), ((.small 181), 1)] (.step [((.small 367), 1), ((.lucas 3761 3 [((.small 2), 4), ((.small 5), 1), ((.small 47), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 276883 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 46147 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 7691 2 [((.small 2), 1), ((.small 5), 1), ((.small 769), 1)]), 1)]), 1)]), 1)] (.step [((.small 7), 1), ((.small 19), 1), ((.lucas 12491 2 [((.small 2), 1), ((.small 5), 1), ((.small 1249), 1)]), 1)] (.step [((.small 829), 1), ((.lucas 2411 6 [((.small 2), 1), ((.small 5), 1), ((.small 241), 1)]), 1)] (.step [((.small 37), 1), ((.small 61), 1), ((.small 887), 1)] (.step [((.small 137), 1), ((.lucas 15271 11 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 509), 1)]), 1)] (.step [((.small 5), 1), ((.small 31), 1), ((.lucas 13597 5 [((.small 2), 2), ((.small 3), 1), ((.small 11), 1), ((.small 103), 1)]), 1)] (.step [((.small 5), 1), ((.small 89), 1), ((.lucas 5867 5 [((.small 2), 1), ((.small 7), 1), ((.small 419), 1)]), 1)] (.prime (.lucas 3168719 11 [((.small 2), 1), ((.small 7), 1), ((.lucas 226337 3 [((.small 2), 5), ((.small 11), 1), ((.small 643), 1)]), 1)]))))))))))))))),
  (.step [((.small 2), 2), ((.small 239), 2)] (.step [((.small 2), 1), ((.small 3), 2), ((.lucas 22307 2 [((.small 2), 1), ((.small 19), 1), ((.small 587), 1)]), 1)] (.step [((.small 149), 1), ((.lucas 5839 6 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 139), 1)]), 1)] (.step [((.small 449), 1), ((.small 1951), 1)] (.step [((.small 491), 1), ((.small 1789), 1)] (.step [((.small 31), 1), ((.lucas 28409 3 [((.small 2), 3), ((.small 53), 1), ((.small 67), 1)]), 1)] (.prime (.lucas 909119 7 [((.small 2), 1), ((.small 7), 1), ((.lucas 64937 3 [((.small 2), 3), ((.lucas 8117 2 [((.small 2), 2), ((.lucas 2029 2 [((.small 2), 2), ((.small 3), 1), ((.small 13), 2)]), 1)]), 1)]), 1)])))))))),
  (.step [((.small 2), 10), ((.small 3), 2), ((.small 5), 2)] (.step [((.small 2), 2), ((.small 3), 2), ((.small 5), 1), ((.lucas 4583 5 [((.small 2), 1), ((.small 29), 1), ((.small 79), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 227533 2 [((.small 2), 2), ((.small 3), 1), ((.small 67), 1), ((.small 283), 1)]), 1)] (.step [((.small 383), 1), ((.lucas 7129 7 [((.small 2), 3), ((.small 3), 4), ((.small 11), 1)]), 1)] (.step [((.small 19), 1), ((.small 29), 1), ((.lucas 4969 11 [((.small 2), 3), ((.small 3), 3), ((.small 23), 1)]), 1)] (.prime (.lucas 2981999 11 [((.small 2), 1), ((.lucas 1490999 11 [((.small 2), 1), ((.small 23), 1), ((.lucas 32413 5 [((.small 2), 2), ((.small 3), 1), ((.small 37), 1), ((.small 73), 1)]), 1)]), 1)])))))))
]

private theorem check0 : checkList 2 452 certs0 = true := by decide

private def certs1 : List TrajCert := [
  (.step [((.small 2), 2), ((.small 241), 2)] (.step [((.small 2), 2), ((.small 5), 1), ((.small 137), 1), ((.small 149), 1)] (.prime (.lucas 869399 11 [((.small 2), 1), ((.lucas 434699 2 [((.small 2), 1), ((.small 11), 1), ((.lucas 19759 3 [((.small 2), 1), ((.small 3), 1), ((.small 37), 1), ((.small 89), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 4), ((.small 11), 4)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.lucas 11887 3 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 283), 1)]), 1)] (.step [((.small 89), 1), ((.lucas 12823 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 2137 10 [((.small 2), 3), ((.small 3), 1), ((.small 89), 1)]), 1)]), 1)] (.prime (.lucas 1154159 13 [((.small 2), 1), ((.small 59), 1), ((.lucas 9781 6 [((.small 2), 2), ((.small 3), 1), ((.small 5), 1), ((.small 163), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 3), 10)] (.step [((.small 2), 1), ((.small 3), 2), ((.small 5), 1), ((.small 83), 2)] (.step [((.small 947), 1), ((.small 1723), 1)] (.step [((.small 31), 1), ((.lucas 52721 3 [((.small 2), 4), ((.small 5), 1), ((.small 659), 1)]), 1)] (.step [((.small 11), 2), ((.small 73), 1), ((.small 191), 1)] (.step [((.small 193), 1), ((.lucas 9791 11 [((.small 2), 1), ((.small 5), 1), ((.small 11), 1), ((.small 89), 1)]), 1)] (.prime (.lucas 1899647 5 [((.small 2), 1), ((.small 7), 1), ((.small 47), 1), ((.lucas 2887 5 [((.small 2), 1), ((.small 3), 1), ((.small 13), 1), ((.small 37), 1)]), 1)])))))))),
  (.step [((.small 2), 6), ((.small 61), 2)] (.step [((.small 2), 3), ((.small 5), 1), ((.lucas 12011 2 [((.small 2), 1), ((.small 5), 1), ((.small 1201), 1)]), 1)] (.prime (.lucas 1081079 19 [((.small 2), 1), ((.lucas 540539 2 [((.small 2), 1), ((.lucas 270269 2 [((.small 2), 2), ((.lucas 67567 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 11261 2 [((.small 2), 2), ((.small 5), 1), ((.small 563), 1)]), 1)]), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 5), 2), ((.small 7), 4)] (.step [((.small 2), 3), ((.small 11), 1), ((.lucas 6907 2 [((.small 2), 1), ((.small 3), 1), ((.small 1151), 1)]), 1)] (.prime (.lucas 1243439 7 [((.small 2), 1), ((.small 7), 1), ((.lucas 88817 3 [((.small 2), 4), ((.small 7), 1), ((.small 13), 1), ((.small 61), 1)]), 1)])))),
  (.step [((.small 2), 4), ((.small 3), 2), ((.small 41), 2)] (.step [((.small 2), 5), ((.small 3), 2), ((.lucas 2411 6 [((.small 2), 1), ((.small 5), 1), ((.small 241), 1)]), 1)] (.prime (.lucas 1975427 2 [((.small 2), 1), ((.lucas 987713 3 [((.small 2), 6), ((.small 11), 1), ((.small 23), 1), ((.small 61), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 13), 2), ((.small 19), 2)] (.step [((.small 2), 2), ((.small 5), 1), ((.small 23), 1), ((.small 1061), 1)] (.step [((.small 5), 1), ((.small 347), 1), ((.small 617), 1)] (.step [((.small 157), 1), ((.lucas 8219 2 [((.small 2), 1), ((.small 7), 1), ((.small 587), 1)]), 1)] (.step [((.small 7), 1), ((.small 11), 1), ((.small 101), 1), ((.small 167), 1)] (.step [((.small 5), 1), ((.small 73), 1), ((.lucas 4507 2 [((.small 2), 1), ((.small 3), 1), ((.small 751), 1)]), 1)] (.step [((.small 29), 1), ((.lucas 69019 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 11503 3 [((.small 2), 1), ((.small 3), 4), ((.small 71), 1)]), 1)]), 1)] (.step [((.small 263), 1), ((.lucas 7873 5 [((.small 2), 6), ((.small 3), 1), ((.small 41), 1)]), 1)] (.step [((.small 5), 1), ((.small 83), 1), ((.lucas 5009 3 [((.small 2), 4), ((.small 313), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 229549 6 [((.small 2), 2), ((.small 3), 1), ((.small 11), 1), ((.small 37), 1), ((.small 47), 1)]), 1)] (.prime (.lucas 2754599 7 [((.small 2), 1), ((.small 7), 1), ((.small 11), 1), ((.small 31), 1), ((.small 577), 1)])))))))))))),
  (.step [((.small 2), 8), ((.small 31), 2)] (.step [((.small 2), 1), ((.small 53), 1), ((.lucas 4787 2 [((.small 2), 1), ((.lucas 2393 3 [((.small 2), 3), ((.small 13), 1), ((.small 23), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.small 53), 1), ((.lucas 2927 5 [((.small 2), 1), ((.small 7), 1), ((.small 11), 1), ((.small 19), 1)]), 1)] (.prime (.lucas 948671 11 [((.small 2), 1), ((.small 5), 1), ((.small 19), 1), ((.lucas 4993 5 [((.small 2), 7), ((.small 3), 1), ((.small 13), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 83), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 17), 1), ((.lucas 6221 3 [((.small 2), 2), ((.small 5), 1), ((.small 311), 1)]), 1)] (.step [((.small 7), 1), ((.small 37), 1), ((.lucas 5189 2 [((.small 2), 2), ((.small 1297), 1)]), 1)] (.prime (.lucas 1577759 7 [((.small 2), 1), ((.small 7), 1), ((.small 13), 1), ((.lucas 8669 2 [((.small 2), 2), ((.small 11), 1), ((.small 197), 1)]), 1)]))))),
  (.step [((.small 2), 4), ((.small 5), 6)] (.step [((.small 2), 2), ((.small 3), 1), ((.small 5), 1), ((.lucas 10091 2 [((.small 2), 1), ((.small 5), 1), ((.small 1009), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 339091 10 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 89), 1), ((.small 127), 1)]), 1)] (.prime (.lucas 2034551 7 [((.small 2), 1), ((.small 5), 2), ((.small 7), 1), ((.lucas 5813 2 [((.small 2), 2), ((.small 1453), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 251), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.lucas 14759 17 [((.small 2), 1), ((.small 47), 1), ((.small 157), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 151817 5 [((.small 2), 3), ((.small 7), 1), ((.lucas 2711 7 [((.small 2), 1), ((.small 5), 1), ((.small 271), 1)]), 1)]), 1)] (.step [((.small 11), 1), ((.small 41), 1), ((.lucas 2693 2 [((.small 2), 2), ((.small 673), 1)]), 1)] (.step [((.small 5), 2), ((.lucas 54311 11 [((.small 2), 1), ((.small 5), 1), ((.lucas 5431 3 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 181), 1)]), 1)]), 1)] (.step [((.small 11), 1), ((.small 269), 1), ((.small 569), 1)] (.step [((.small 499), 1), ((.lucas 3701 2 [((.small 2), 2), ((.small 5), 2), ((.small 37), 1)]), 1)] (.step [((.small 19), 1), ((.small 37), 1), ((.lucas 2633 3 [((.small 2), 3), ((.small 7), 1), ((.small 47), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 285977 3 [((.small 2), 3), ((.lucas 35747 2 [((.small 2), 1), ((.small 61), 1), ((.small 293), 1)]), 1)]), 1)] (.prime (.lucas 2287823 5 [((.small 2), 1), ((.small 193), 1), ((.lucas 5927 5 [((.small 2), 1), ((.lucas 2963 2 [((.small 2), 1), ((.small 1481), 1)]), 1)]), 1)]))))))))))),
  (.step [((.small 2), 6), ((.small 3), 4), ((.small 7), 2)] (.step [((.small 2), 1), ((.lucas 437959 3 [((.small 2), 1), ((.small 3), 2), ((.small 29), 1), ((.small 839), 1)]), 1)] (.step [((.small 7), 1), ((.small 17), 1), ((.small 61), 1), ((.small 181), 1)] (.step [((.small 5), 1), ((.lucas 324979 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 54163 2 [((.small 2), 1), ((.small 3), 3), ((.small 17), 1), ((.small 59), 1)]), 1)]), 1)] (.step [((.small 193), 1), ((.lucas 10103 5 [((.small 2), 1), ((.lucas 5051 2 [((.small 2), 1), ((.small 5), 2), ((.small 101), 1)]), 1)]), 1)] (.step [((.small 5), 2), ((.small 7), 1), ((.small 23), 1), ((.small 487), 1)] (.step [((.small 5), 2), ((.small 223), 1), ((.small 521), 1)] (.step [((.small 67), 1), ((.lucas 54101 3 [((.small 2), 2), ((.small 5), 2), ((.small 541), 1)]), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.lucas 56599 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 9433 5 [((.small 2), 3), ((.small 3), 2), ((.small 131), 1)]), 1)]), 1)] (.step [((.small 13), 1), ((.small 23), 1), ((.lucas 15901 10 [((.small 2), 2), ((.small 3), 1), ((.small 5), 2), ((.small 53), 1)]), 1)] (.step [((.small 109), 1), ((.lucas 49019 2 [((.small 2), 1), ((.lucas 24509 2 [((.small 2), 2), ((.small 11), 1), ((.small 557), 1)]), 1)]), 1)] (.step [((.small 1013), 1), ((.lucas 5323 5 [((.small 2), 1), ((.small 3), 1), ((.small 887), 1)]), 1)] (.step [((.small 5), 1), ((.small 97), 1), ((.lucas 11131 2 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 7), 1), ((.small 53), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 1309123 3 [((.small 2), 1), ((.small 3), 4), ((.lucas 8081 3 [((.small 2), 4), ((.small 5), 1), ((.small 101), 1)]), 1)]), 1)] (.step [((.small 13), 1), ((.small 113), 1), ((.lucas 5347 3 [((.small 2), 1), ((.small 3), 5), ((.small 11), 1)]), 1)] (.step [((.small 71), 1), ((.small 239), 1), ((.small 503), 1)] (.step [((.small 53), 1), ((.small 73), 1), ((.lucas 2251 7 [((.small 2), 1), ((.small 3), 2), ((.small 5), 3)]), 1)] (.prime (.lucas 8998991 11 [((.small 2), 1), ((.small 5), 1), ((.small 7), 1), ((.small 11), 1), ((.small 13), 1), ((.small 29), 1), ((.small 31), 1)]))))))))))))))))))),
  (.step [((.small 2), 2), ((.small 11), 2), ((.small 23), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 53), 1), ((.small 1619), 1)] (.step [((.small 43), 1), ((.lucas 24413 2 [((.small 2), 2), ((.small 17), 1), ((.small 359), 1)]), 1)] (.step [((.small 5), 1), ((.small 23), 1), ((.lucas 9341 2 [((.small 2), 2), ((.small 5), 1), ((.small 467), 1)]), 1)] (.step [((.small 23), 2), ((.lucas 2543 5 [((.small 2), 1), ((.small 31), 1), ((.small 41), 1)]), 1)] (.step [((.small 43), 1), ((.lucas 32717 2 [((.small 2), 2), ((.lucas 8179 2 [((.small 2), 1), ((.small 3), 1), ((.small 29), 1), ((.small 47), 1)]), 1)]), 1)] (.step [((.small 563), 1), ((.lucas 2557 2 [((.small 2), 2), ((.small 3), 2), ((.small 71), 1)]), 1)] (.step [((.small 61), 1), ((.small 67), 1), ((.small 353), 1)] (.step [((.small 7), 1), ((.lucas 213209 3 [((.small 2), 3), ((.small 29), 1), ((.small 919), 1)]), 1)] (.prime (.lucas 1705679 19 [((.small 2), 1), ((.small 13), 1), ((.small 17), 2), ((.small 227), 1)]))))))))))),
  (.step [((.small 2), 4), ((.small 127), 2)] (.step [((.small 2), 1), ((.lucas 251983 3 [((.small 2), 1), ((.small 3), 2), ((.lucas 13999 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 2333 2 [((.small 2), 2), ((.small 11), 1), ((.small 53), 1)]), 1)]), 1)]), 1)] (.step [((.small 7), 1), ((.small 79), 1), ((.small 1367), 1)] (.prime (.lucas 875519 7 [((.small 2), 1), ((.small 7), 1), ((.small 23), 1), ((.lucas 2719 3 [((.small 2), 1), ((.small 3), 2), ((.small 151), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 5), 2), ((.small 17), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.lucas 144341 2 [((.small 2), 2), ((.small 5), 1), ((.small 7), 1), ((.small 1031), 1)]), 1)] (.step [((.small 467), 1), ((.lucas 3709 2 [((.small 2), 2), ((.small 3), 2), ((.small 103), 1)]), 1)] (.step [((.small 31), 1), ((.lucas 56009 3 [((.small 2), 3), ((.lucas 7001 3 [((.small 2), 3), ((.small 5), 3), ((.small 7), 1)]), 1)]), 1)] (.prime (.lucas 1792319 7 [((.small 2), 1), ((.small 11), 1), ((.small 257), 1), ((.small 317), 1)]))))))
]

private theorem check1 : checkList 2 482 certs1 = true := by decide

private def certs2 : List TrajCert := [
  (.step [((.small 2), 18)] (.step [((.small 2), 1), ((.small 3), 3), ((.small 7), 1), ((.small 19), 1), ((.small 73), 1)] (.step [((.small 73), 1), ((.lucas 19463 5 [((.small 2), 1), ((.small 37), 1), ((.small 263), 1)]), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.lucas 22159 6 [((.small 2), 1), ((.small 3), 2), ((.small 1231), 1)]), 1)] (.step [((.small 127), 1), ((.lucas 14657 3 [((.small 2), 6), ((.small 229), 1)]), 1)] (.prime (.lucas 1876223 5 [((.small 2), 1), ((.small 17), 1), ((.small 139), 1), ((.small 397), 1)]))))))),
  (.step [((.small 2), 2), ((.small 257), 2)] (.step [((.small 2), 2), ((.small 3), 2), ((.lucas 12893 3 [((.small 2), 2), ((.small 11), 1), ((.small 293), 1)]), 1)] (.step [((.small 127), 1), ((.lucas 9239 19 [((.small 2), 1), ((.small 31), 1), ((.small 149), 1)]), 1)] (.step [((.small 677), 1), ((.small 1747), 1)] (.step [((.small 29), 1), ((.lucas 40867 2 [((.small 2), 1), ((.small 3), 1), ((.small 7), 2), ((.small 139), 1)]), 1)] (.step [((.small 61), 1), ((.small 101), 1), ((.small 199), 1)] (.step [((.small 353), 1), ((.lucas 3583 3 [((.small 2), 1), ((.small 3), 2), ((.small 199), 1)]), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.small 131), 1), ((.small 149), 1)] (.step [((.small 23), 1), ((.lucas 72313 5 [((.small 2), 3), ((.small 3), 1), ((.small 23), 1), ((.small 131), 1)]), 1)] (.step [((.small 5), 1), ((.small 31), 1), ((.lucas 11197 2 [((.small 2), 2), ((.small 3), 2), ((.small 311), 1)]), 1)] (.step [((.small 5), 1), ((.small 7), 1), ((.small 47), 1), ((.small 1307), 1)] (.step [((.small 991), 1), ((.lucas 3041 3 [((.small 2), 5), ((.small 5), 1), ((.small 19), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 274333 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 22861 2 [((.small 2), 2), ((.small 3), 2), ((.small 5), 1), ((.small 127), 1)]), 1)]), 1)] (.step [((.small 1637), 1), ((.lucas 2011 3 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 67), 1)]), 1)] (.step [((.small 5), 1), ((.small 11), 1), ((.lucas 59921 3 [((.small 2), 4), ((.small 5), 1), ((.small 7), 1), ((.small 107), 1)]), 1)] (.prime (.lucas 4314383 5 [((.small 2), 1), ((.small 241), 1), ((.lucas 8951 13 [((.small 2), 1), ((.small 5), 2), ((.small 179), 1)]), 1)]))))))))))))))))),
  (.step [((.small 2), 4), ((.small 3), 2), ((.small 43), 2)] (.step [((.small 2), 1), ((.lucas 381439 6 [((.small 2), 1), ((.small 3), 2), ((.lucas 21191 7 [((.small 2), 1), ((.small 5), 1), ((.small 13), 1), ((.small 163), 1)]), 1)]), 1)] (.step [((.small 11), 1), ((.small 23), 1), ((.lucas 4523 5 [((.small 2), 1), ((.small 7), 1), ((.small 17), 1), ((.small 19), 1)]), 1)] (.prime (.lucas 1302911 11 [((.small 2), 1), ((.small 5), 1), ((.small 7), 2), ((.lucas 2659 2 [((.small 2), 1), ((.small 3), 1), ((.small 443), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 7), 2), ((.small 37), 2)] (.step [((.small 2), 4), ((.small 13), 1), ((.lucas 2699 2 [((.small 2), 1), ((.small 19), 1), ((.small 71), 1)]), 1)] (.step [((.small 59), 1), ((.lucas 19861 11 [((.small 2), 2), ((.small 3), 1), ((.small 5), 1), ((.small 331), 1)]), 1)] (.prime (.lucas 1191719 7 [((.small 2), 1), ((.small 11), 1), ((.small 19), 1), ((.lucas 2851 2 [((.small 2), 1), ((.small 3), 1), ((.small 5), 2), ((.small 19), 1)]), 1)]))))),
  (.step [((.small 2), 6), ((.small 5), 2), ((.small 13), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.lucas 72047 5 [((.small 2), 1), ((.small 13), 1), ((.small 17), 1), ((.small 163), 1)]), 1)] (.step [((.small 463), 1), ((.lucas 2801 3 [((.small 2), 4), ((.small 5), 2), ((.small 7), 1)]), 1)] (.prime (.lucas 1300127 5 [((.small 2), 1), ((.small 17), 1), ((.lucas 38239 13 [((.small 2), 1), ((.small 3), 1), ((.lucas 6373 2 [((.small 2), 2), ((.small 3), 3), ((.small 59), 1)]), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 3), 4), ((.small 29), 2)] (.step [((.small 2), 3), ((.small 3), 1), ((.small 59), 1), ((.small 521), 1)] (.step [((.small 7), 2), ((.lucas 38351 11 [((.small 2), 1), ((.small 5), 2), ((.small 13), 1), ((.small 59), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 198733 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 16561 7 [((.small 2), 4), ((.small 3), 2), ((.small 5), 1), ((.small 23), 1)]), 1)]), 1)] (.step [((.small 1193), 1), ((.small 1999), 1)] (.step [((.small 131), 1), ((.lucas 18229 2 [((.small 2), 2), ((.small 3), 1), ((.small 7), 2), ((.small 31), 1)]), 1)] (.step [((.small 53), 1), ((.lucas 45403 3 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 23), 1), ((.small 47), 1)]), 1)] (.step [((.small 5), 1), ((.small 439), 1), ((.small 1117), 1)] (.step [((.small 79), 1), ((.lucas 37361 3 [((.small 2), 4), ((.small 5), 1), ((.small 467), 1)]), 1)] (.step [((.small 191), 1), ((.lucas 15649 11 [((.small 2), 5), ((.small 3), 1), ((.small 163), 1)]), 1)] (.step [((.small 7), 1), ((.small 31), 1), ((.small 61), 1), ((.small 227), 1)] (.step [((.small 5), 1), ((.small 199), 1), ((.lucas 3637 2 [((.small 2), 2), ((.small 3), 2), ((.small 101), 1)]), 1)] (.step [((.small 7), 1), ((.small 431), 1), ((.small 1447), 1)] (.step [((.small 37), 1), ((.small 211), 1), ((.small 641), 1)] (.prime (.lucas 5171951 11 [((.small 2), 1), ((.small 5), 2), ((.small 7), 2), ((.lucas 2111 7 [((.small 2), 1), ((.small 5), 1), ((.small 211), 1)]), 1)])))))))))))))))),
  (.step [((.small 2), 4), ((.small 131), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 47), 1), ((.small 1901), 1)] (.prime (.lucas 1095551 13 [((.small 2), 1), ((.small 5), 2), ((.lucas 21911 13 [((.small 2), 1), ((.small 5), 1), ((.small 7), 1), ((.small 313), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 263), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 17), 1), ((.small 953), 1)] (.prime (.lucas 1236383 5 [((.small 2), 1), ((.small 7), 1), ((.small 47), 1), ((.small 1879), 1)])))),
  (.step [((.small 2), 8), ((.small 3), 2), ((.small 11), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.lucas 147253 2 [((.small 2), 2), ((.small 3), 1), ((.small 7), 1), ((.small 1753), 1)]), 1)] (.step [((.small 397), 1), ((.lucas 4451 2 [((.small 2), 1), ((.small 5), 2), ((.small 89), 1)]), 1)] (.step [((.small 5), 1), ((.small 389), 1), ((.small 911), 1)] (.prime (.lucas 2134079 23 [((.small 2), 1), ((.small 17), 1), ((.small 23), 1), ((.lucas 2729 3 [((.small 2), 3), ((.small 11), 1), ((.small 31), 1)]), 1)])))))),
  (.step [((.small 2), 2), ((.small 5), 2), ((.small 53), 2)] (.step [((.small 2), 1), ((.small 3), 4), ((.small 5), 1), ((.small 13), 1), ((.small 59), 1)] (.prime (.lucas 1829519 19 [((.small 2), 1), ((.small 139), 1), ((.lucas 6581 14 [((.small 2), 2), ((.small 5), 1), ((.small 7), 1), ((.small 47), 1)]), 1)])))),
  (.step [((.small 2), 4), ((.small 7), 2), ((.small 19), 2)] (.step [((.small 2), 1), ((.lucas 336613 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 28051 2 [((.small 2), 1), ((.small 3), 1), ((.small 5), 2), ((.small 11), 1), ((.small 17), 1)]), 1)]), 1)] (.step [((.small 7), 2), ((.small 37), 1), ((.small 557), 1)] (.step [((.small 7), 1), ((.small 23), 1), ((.lucas 7507 2 [((.small 2), 1), ((.small 3), 3), ((.small 139), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 288307 2 [((.small 2), 1), ((.small 3), 3), ((.small 19), 1), ((.small 281), 1)]), 1)] (.step [((.small 7), 2), ((.small 43), 1), ((.small 821), 1)] (.step [((.small 5), 2), ((.lucas 82463 5 [((.small 2), 1), ((.lucas 41231 7 [((.small 2), 1), ((.small 5), 1), ((.small 7), 1), ((.small 19), 1), ((.small 31), 1)]), 1)]), 1)] (.step [((.small 127), 1), ((.lucas 20129 3 [((.small 2), 5), ((.small 17), 1), ((.small 37), 1)]), 1)] (.step [((.small 13), 1), ((.small 17), 1), ((.small 89), 1), ((.small 131), 1)] (.step [((.small 47), 1), ((.lucas 63697 5 [((.small 2), 4), ((.small 3), 1), ((.small 1327), 1)]), 1)] (.step [((.small 61), 1), ((.lucas 50123 2 [((.small 2), 1), ((.small 19), 1), ((.small 1319), 1)]), 1)] (.step [((.small 11), 1), ((.small 47), 1), ((.lucas 6011 2 [((.small 2), 1), ((.small 5), 1), ((.small 601), 1)]), 1)] (.prime (.lucas 3462911 11 [((.small 2), 1), ((.small 5), 1), ((.small 11), 1), ((.lucas 31481 6 [((.small 2), 3), ((.small 5), 1), ((.small 787), 1)]), 1)])))))))))))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 89), 2)] (.step [((.small 2), 3), ((.small 3), 6), ((.small 5), 3)] (.step [((.small 491), 1), ((.lucas 5209 17 [((.small 2), 3), ((.small 3), 1), ((.small 7), 1), ((.small 31), 1)]), 1)] (.step [((.small 11), 1), ((.small 199), 1), ((.small 1171), 1)] (.step [((.small 11), 1), ((.lucas 255709 6 [((.small 2), 2), ((.small 3), 2), ((.lucas 7103 5 [((.small 2), 1), ((.small 53), 1), ((.small 67), 1)]), 1)]), 1)] (.step [((.small 19), 1), ((.small 29), 1), ((.lucas 5569 13 [((.small 2), 6), ((.small 3), 1), ((.small 29), 1)]), 1)] (.step [((.small 1307), 1), ((.lucas 2557 2 [((.small 2), 2), ((.small 3), 2), ((.small 71), 1)]), 1)] (.step [((.small 349), 1), ((.lucas 9587 2 [((.small 2), 1), ((.lucas 4793 3 [((.small 2), 3), ((.small 599), 1)]), 1)]), 1)] (.step [((.small 19), 1), ((.small 239), 1), ((.small 739), 1)] (.step [((.small 11), 1), ((.small 137), 1), ((.lucas 2357 2 [((.small 2), 2), ((.small 19), 1), ((.small 31), 1)]), 1)] (.step [((.small 233), 1), ((.lucas 16759 3 [((.small 2), 1), ((.small 3), 2), ((.small 7), 2), ((.small 19), 1)]), 1)] (.step [((.small 1777), 1), ((.lucas 2207 5 [((.small 2), 1), ((.small 1103), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 356893 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 29741 2 [((.small 2), 2), ((.small 5), 1), ((.small 1487), 1)]), 1)]), 1)] (.prime (.lucas 4282727 5 [((.small 2), 1), ((.small 7), 1), ((.small 509), 1), ((.small 601), 1)]))))))))))))))),
  (.step [((.small 2), 6), ((.small 67), 2)] (.step [((.small 2), 1), ((.lucas 289369 7 [((.small 2), 3), ((.small 3), 2), ((.lucas 4019 2 [((.small 2), 1), ((.small 7), 2), ((.small 41), 1)]), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 78919 3 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 1879), 1)]), 1)] (.step [((.small 127), 1), ((.lucas 7457 3 [((.small 2), 5), ((.small 233), 1)]), 1)] (.prime (.lucas 954623 5 [((.small 2), 1), ((.small 29), 1), ((.small 109), 1), ((.small 151), 1)])))))),
  (.step [((.small 2), 2), ((.small 269), 2)] (.step [((.small 2), 9), ((.small 3), 1), ((.small 331), 1)] (.step [((.small 631), 1), ((.lucas 2153 3 [((.small 2), 3), ((.small 269), 1)]), 1)] (.step [((.small 11), 1), ((.lucas 123757 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 10313 3 [((.small 2), 3), ((.small 1289), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 297019 2 [((.small 2), 1), ((.small 3), 2), ((.small 29), 1), ((.small 569), 1)]), 1)] (.step [((.small 139), 1), ((.lucas 12821 2 [((.small 2), 2), ((.small 5), 1), ((.small 641), 1)]), 1)] (.step [((.small 11), 1), ((.small 13), 1), ((.lucas 12553 5 [((.small 2), 3), ((.small 3), 1), ((.small 523), 1)]), 1)] (.step [((.small 17), 1), ((.small 97), 1), ((.small 1279), 1)] (.step [((.small 809), 1), ((.lucas 2791 6 [((.small 2), 1), ((.small 3), 2), ((.small 5), 1), ((.small 31), 1)]), 1)] (.step [((.small 13), 1), ((.small 41), 1), ((.lucas 4243 2 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 101), 1)]), 1)] (.step [((.small 11), 1), ((.small 89), 1), ((.lucas 2549 2 [((.small 2), 2), ((.small 7), 2), ((.small 13), 1)]), 1)] (.prime (.lucas 2753999 19 [((.small 2), 1), ((.small 13), 1), ((.small 73), 1), ((.small 1451), 1)]))))))))))))),
  (.step [((.small 2), 4), ((.small 3), 6), ((.small 5), 2)] (.step [((.small 2), 2), ((.small 3), 2), ((.small 163), 1), ((.small 179), 1)] (.prime (.lucas 2686319 11 [((.small 2), 1), ((.small 61), 1), ((.small 97), 1), ((.small 227), 1)]))))
]

private theorem check2 : checkList 2 512 certs2 = true := by decide

private def certs3 : List TrajCert := [
  (.step [((.small 2), 2), ((.small 271), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.lucas 51599 7 [((.small 2), 1), ((.lucas 25799 7 [((.small 2), 1), ((.lucas 12899 2 [((.small 2), 1), ((.lucas 6449 3 [((.small 2), 4), ((.small 13), 1), ((.small 31), 1)]), 1)]), 1)]), 1)]), 1)] (.prime (.lucas 928799 7 [((.small 2), 1), ((.small 13), 1), ((.small 139), 1), ((.small 257), 1)])))),
  (.step [((.small 2), 10), ((.small 17), 2)] (.step [((.small 2), 2), ((.small 3), 1), ((.lucas 52369 13 [((.small 2), 4), ((.small 3), 1), ((.small 1091), 1)]), 1)] (.step [((.small 727), 1), ((.lucas 2017 5 [((.small 2), 5), ((.small 3), 2), ((.small 7), 1)]), 1)] (.step [((.small 3), 1), ((.small 251), 1), ((.small 1951), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.lucas 30271 3 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 1009), 1)]), 1)] (.step [((.small 641), 1), ((.lucas 3967 6 [((.small 2), 1), ((.small 3), 1), ((.small 661), 1)]), 1)] (.step [((.small 5), 1), ((.small 577), 1), ((.small 883), 1)] (.step [((.small 11), 1), ((.lucas 278701 21 [((.small 2), 2), ((.small 3), 1), ((.small 5), 2), ((.small 929), 1)]), 1)] (.prime (.lucas 3344423 5 [((.small 2), 1), ((.small 73), 1), ((.lucas 22907 5 [((.small 2), 1), ((.small 13), 1), ((.small 881), 1)]), 1)])))))))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 7), 2), ((.small 13), 2)] (.step [((.small 2), 2), ((.small 5), 1), ((.small 31), 1), ((.small 1531), 1)] (.step [((.small 139), 1), ((.lucas 14813 2 [((.small 2), 2), ((.small 7), 1), ((.small 23), 2)]), 1)] (.step [((.small 773), 1), ((.lucas 2683 2 [((.small 2), 1), ((.small 3), 2), ((.small 149), 1)]), 1)] (.step [((.small 5), 1), ((.small 29), 1), ((.lucas 14327 5 [((.small 2), 1), ((.small 13), 1), ((.small 19), 1), ((.small 29), 1)]), 1)] (.step [((.small 157), 1), ((.lucas 16427 2 [((.small 2), 1), ((.small 43), 1), ((.small 191), 1)]), 1)] (.step [((.small 97), 1), ((.lucas 26759 13 [((.small 2), 1), ((.small 17), 1), ((.small 787), 1)]), 1)] (.prime (.lucas 2622479 13 [((.small 2), 1), ((.lucas 1311239 13 [((.small 2), 1), ((.small 31), 1), ((.lucas 21149 3 [((.small 2), 2), ((.small 17), 1), ((.small 311), 1)]), 1)]), 1)]))))))))),
  (.step [((.small 2), 4), ((.small 137), 2)] (.step [((.small 2), 2), ((.small 3), 7), ((.small 67), 1)] (.prime (.lucas 1561279 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 260213 2 [((.small 2), 2), ((.lucas 65053 5 [((.small 2), 2), ((.small 3), 2), ((.small 13), 1), ((.small 139), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 5), 4), ((.small 11), 2)] (.step [((.small 2), 1), ((.small 3), 3), ((.small 5), 1), ((.lucas 2693 2 [((.small 2), 2), ((.small 673), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 277097 3 [((.small 2), 3), ((.small 19), 1), ((.small 1823), 1)]), 1)] (.step [((.small 17), 1), ((.lucas 130399 3 [((.small 2), 1), ((.small 3), 1), ((.small 103), 1), ((.small 211), 1)]), 1)] (.step [((.small 191), 1), ((.lucas 12289 11 [((.small 2), 12), ((.small 3), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 337097 3 [((.small 2), 3), ((.small 29), 1), ((.small 1453), 1)]), 1)] (.step [((.small 31), 1), ((.lucas 86993 3 [((.small 2), 4), ((.lucas 5437 5 [((.small 2), 2), ((.small 3), 2), ((.small 151), 1)]), 1)]), 1)] (.step [((.small 13), 1), ((.small 197), 1), ((.small 1087), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.lucas 46399 3 [((.small 2), 1), ((.small 3), 1), ((.small 11), 1), ((.small 19), 1), ((.small 37), 1)]), 1)] (.step [((.small 31), 1), ((.small 59), 1), ((.lucas 2131 2 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 71), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 584777 3 [((.small 2), 3), ((.small 67), 1), ((.small 1091), 1)]), 1)] (.step [((.small 11), 2), ((.small 23), 1), ((.small 41), 2)] (.step [((.small 5), 1), ((.small 619), 1), ((.small 1777), 1)] (.prime (.lucas 6614159 13 [((.small 2), 1), ((.small 599), 1), ((.lucas 5521 11 [((.small 2), 4), ((.small 3), 1), ((.small 5), 1), ((.small 23), 1)]), 1)]))))))))))))))),
  (.step [((.small 2), 6), ((.small 3), 2), ((.small 23), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 17), 1), ((.lucas 8951 13 [((.small 2), 1), ((.small 5), 2), ((.small 179), 1)]), 1)] (.step [((.small 7), 1), ((.small 17), 1), ((.lucas 16249 17 [((.small 2), 3), ((.small 3), 1), ((.small 677), 1)]), 1)] (.step [((.small 17), 1), ((.small 59), 1), ((.lucas 2333 2 [((.small 2), 2), ((.small 11), 1), ((.small 53), 1)]), 1)] (.step [((.small 103), 1), ((.lucas 24473 3 [((.small 2), 3), ((.small 7), 1), ((.small 19), 1), ((.small 23), 1)]), 1)] (.step [((.small 5), 1), ((.small 23), 1), ((.lucas 22133 2 [((.small 2), 2), ((.small 11), 1), ((.small 503), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 637459 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 106243 3 [((.small 2), 1), ((.small 3), 1), ((.lucas 17707 3 [((.small 2), 1), ((.small 3), 1), ((.small 13), 1), ((.small 227), 1)]), 1)]), 1)]), 1)] (.prime (.lucas 3824759 7 [((.small 2), 1), ((.small 7), 1), ((.small 229), 1), ((.small 1193), 1)]))))))))),
  (.step [((.small 2), 2), ((.small 277), 2)] (.step [((.small 2), 3), ((.small 43), 1), ((.small 1567), 1)] (.prime (.lucas 1034879 19 [((.small 2), 1), ((.small 13), 1), ((.small 53), 1), ((.small 751), 1)])))),
  (.step [((.small 2), 4), ((.small 139), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.small 23), 1), ((.small 43), 1), ((.small 61), 1)] (.step [((.small 5), 1), ((.lucas 235699 2 [((.small 2), 1), ((.small 3), 1), ((.small 163), 1), ((.small 241), 1)]), 1)] (.step [((.small 53), 1), ((.lucas 26683 2 [((.small 2), 1), ((.small 3), 1), ((.lucas 4447 3 [((.small 2), 1), ((.small 3), 2), ((.small 13), 1), ((.small 19), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.small 97), 1), ((.lucas 2971 10 [((.small 2), 1), ((.small 3), 3), ((.small 5), 1), ((.small 11), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 349507 2 [((.small 2), 1), ((.small 3), 2), ((.lucas 19417 5 [((.small 2), 3), ((.small 3), 1), ((.small 809), 1)]), 1)]), 1)] (.prime (.lucas 2097047 10 [((.small 2), 1), ((.small 7), 1), ((.small 47), 1), ((.lucas 3187 2 [((.small 2), 1), ((.small 3), 3), ((.small 59), 1)]), 1)])))))))),
  (.step [((.small 2), 2), ((.small 3), 4), ((.small 31), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.small 151), 1), ((.small 557), 1)] (.prime (.lucas 1526687 5 [((.small 2), 1), ((.small 7), 1), ((.lucas 109049 3 [((.small 2), 3), ((.small 43), 1), ((.small 317), 1)]), 1)])))),
  (.step [((.small 2), 8), ((.small 5), 2), ((.small 7), 2)] (.step [((.small 2), 3), ((.small 59), 1), ((.small 1913), 1)] (.prime (.lucas 1722599 7 [((.small 2), 1), ((.lucas 861299 2 [((.small 2), 1), ((.lucas 430649 3 [((.small 2), 3), ((.lucas 53831 7 [((.small 2), 1), ((.small 5), 1), ((.small 7), 1), ((.small 769), 1)]), 1)]), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 281), 2)] (.step [((.small 2), 2), ((.small 3), 1), ((.small 5), 2), ((.small 43), 2)] (.prime (.lucas 1643123 2 [((.small 2), 1), ((.small 13), 1), ((.lucas 63197 2 [((.small 2), 2), ((.small 7), 1), ((.small 37), 1), ((.small 61), 1)]), 1)])))),
  (.step [((.small 2), 4), ((.small 3), 2), ((.small 47), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.lucas 30319 3 [((.small 2), 1), ((.small 3), 1), ((.small 31), 1), ((.small 163), 1)]), 1)] (.step [((.small 821), 1), ((.lucas 2659 2 [((.small 2), 1), ((.small 3), 1), ((.small 443), 1)]), 1)] (.prime (.lucas 2186519 11 [((.small 2), 1), ((.small 23), 1), ((.lucas 47533 2 [((.small 2), 2), ((.small 3), 1), ((.small 17), 1), ((.small 233), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 283), 2)] (.step [((.small 2), 1), ((.small 5), 1), ((.small 127), 1), ((.small 443), 1)] (.step [((.small 5), 2), ((.small 17), 1), ((.small 29), 1), ((.small 83), 1)] (.prime (.lucas 1406159 19 [((.small 2), 1), ((.small 13), 1), ((.lucas 54083 2 [((.small 2), 1), ((.small 7), 1), ((.lucas 3863 5 [((.small 2), 1), ((.small 1931), 1)]), 1)]), 1)]))))),
  (.step [((.small 2), 6), ((.small 71), 2)] (.step [((.small 2), 1), ((.small 3), 3), ((.small 5), 2), ((.small 13), 1), ((.small 37), 1)] (.prime (.lucas 1979039 23 [((.small 2), 1), ((.small 17), 1), ((.lucas 58207 5 [((.small 2), 1), ((.small 3), 1), ((.small 89), 1), ((.small 109), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 5), 2), ((.small 19), 2)] (.step [((.small 2), 4), ((.small 5), 2), ((.lucas 2687 5 [((.small 2), 1), ((.small 17), 1), ((.small 79), 1)]), 1)] (.step [((.small 17), 1), ((.small 47), 1), ((.small 53), 1), ((.small 61), 1)] (.prime (.lucas 2892671 11 [((.small 2), 1), ((.small 5), 1), ((.small 11), 1), ((.lucas 26297 3 [((.small 2), 3), ((.small 19), 1), ((.small 173), 1)]), 1)])))))
]

private theorem check3 : checkList 2 542 certs3 = true := by decide

private def certs4 : List TrajCert := [
  (.step [((.small 2), 4), ((.small 11), 2), ((.small 13), 2)] (.step [((.small 2), 2), ((.small 53), 1), ((.lucas 3559 3 [((.small 2), 1), ((.small 3), 1), ((.small 593), 1)]), 1)] (.step [((.small 31), 1), ((.small 83), 1), ((.small 523), 1)] (.step [((.small 13), 1), ((.lucas 108347 2 [((.small 2), 1), ((.small 7), 1), ((.small 71), 1), ((.small 109), 1)]), 1)] (.prime (.lucas 1516871 11 [((.small 2), 1), ((.small 5), 1), ((.lucas 151687 3 [((.small 2), 1), ((.small 3), 3), ((.small 53), 2)]), 1)])))))),
  (.step [((.small 2), 2), ((.small 7), 2), ((.small 41), 2)] (.step [((.small 2), 2), ((.lucas 171869 2 [((.small 2), 2), ((.lucas 42967 3 [((.small 2), 1), ((.small 3), 2), ((.small 7), 1), ((.small 11), 1), ((.small 31), 1)]), 1)]), 1)] (.step [((.small 499), 1), ((.lucas 2411 6 [((.small 2), 1), ((.small 5), 1), ((.small 241), 1)]), 1)] (.prime (.lucas 1205999 7 [((.small 2), 1), ((.lucas 602999 11 [((.small 2), 1), ((.small 11), 1), ((.lucas 27409 13 [((.small 2), 4), ((.small 3), 1), ((.small 571), 1)]), 1)]), 1)]))))),
  (.step [((.small 2), 12), ((.small 3), 4)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.lucas 33037 2 [((.small 2), 2), ((.small 3), 1), ((.lucas 2753 3 [((.small 2), 6), ((.small 43), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.small 389), 1), ((.small 1223), 1)] (.prime (.lucas 2864159 7 [((.small 2), 1), ((.small 11), 1), ((.small 101), 1), ((.small 1289), 1)]))))),
  (.step [((.small 2), 2), ((.small 17), 4)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 19), 1), ((.lucas 5449 7 [((.small 2), 3), ((.small 3), 1), ((.small 227), 1)]), 1)] (.step [((.small 7), 1), ((.small 11), 1), ((.lucas 16987 3 [((.small 2), 1), ((.small 3), 1), ((.small 19), 1), ((.small 149), 1)]), 1)] (.step [((.small 67), 1), ((.small 101), 1), ((.small 241), 1)] (.step [((.small 47), 1), ((.small 71), 1), ((.small 503), 1)] (.step [((.small 739), 1), ((.lucas 2357 2 [((.small 2), 2), ((.small 19), 1), ((.small 31), 1)]), 1)] (.step [((.small 11), 1), ((.small 41), 1), ((.small 53), 1), ((.small 73), 1)] (.prime (.lucas 2013983 5 [((.small 2), 1), ((.lucas 1006991 13 [((.small 2), 1), ((.small 5), 1), ((.lucas 100699 2 [((.small 2), 1), ((.small 3), 1), ((.small 13), 1), ((.small 1291), 1)]), 1)]), 1)]))))))))),
  (.step [((.small 2), 4), ((.small 5), 2), ((.small 29), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.lucas 27901 2 [((.small 2), 2), ((.small 3), 2), ((.small 5), 2), ((.small 31), 1)]), 1)] (.step [((.small 823), 1), ((.lucas 2441 6 [((.small 2), 3), ((.small 5), 1), ((.small 61), 1)]), 1)] (.step [((.small 61), 1), ((.lucas 32987 2 [((.small 2), 1), ((.lucas 16493 2 [((.small 2), 2), ((.small 7), 1), ((.small 19), 1), ((.small 31), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.small 19), 1), ((.lucas 21529 11 [((.small 2), 3), ((.small 3), 2), ((.small 13), 1), ((.small 23), 1)]), 1)] (.step [((.small 37), 1), ((.lucas 69827 2 [((.small 2), 1), ((.lucas 34913 3 [((.small 2), 5), ((.small 1091), 1)]), 1)]), 1)] (.step [((.small 167), 1), ((.lucas 15889 21 [((.small 2), 4), ((.small 3), 1), ((.small 331), 1)]), 1)] (.step [((.small 19), 1), ((.small 109), 1), ((.small 1289), 1)] (.step [((.small 101), 1), ((.lucas 28099 2 [((.small 2), 1), ((.small 3), 2), ((.small 7), 1), ((.small 223), 1)]), 1)] (.step [((.small 7), 1), ((.small 71), 1), ((.small 73), 1), ((.small 79), 1)] (.step [((.small 1087), 1), ((.lucas 3137 3 [((.small 2), 6), ((.small 7), 2)]), 1)] (.step [((.small 23), 1), ((.small 79), 1), ((.small 1879), 1)] (.step [((.small 7), 1), ((.small 41), 1), ((.lucas 12577 10 [((.small 2), 5), ((.small 3), 1), ((.small 131), 1)]), 1)] (.prime (.lucas 4226207 5 [((.small 2), 1), ((.small 503), 1), ((.lucas 4201 11 [((.small 2), 3), ((.small 3), 1), ((.small 5), 2), ((.small 7), 1)]), 1)]))))))))))))))),
  (.step [((.small 2), 2), ((.small 3), 2), ((.small 97), 2)] (.step [((.small 2), 4), ((.small 139), 1), ((.small 389), 1)] (.step [((.small 103), 1), ((.lucas 16433 3 [((.small 2), 4), ((.small 13), 1), ((.small 79), 1)]), 1)] (.step [((.small 5), 1), ((.lucas 341827 2 [((.small 2), 1), ((.small 3), 1), ((.small 23), 1), ((.lucas 2477 2 [((.small 2), 2), ((.small 619), 1)]), 1)]), 1)] (.step [((.small 29), 1), ((.small 197), 1), ((.small 359), 1)] (.prime (.lucas 2138399 7 [((.small 2), 1), ((.lucas 1069199 29 [((.small 2), 1), ((.small 13), 1), ((.small 17), 1), ((.small 41), 1), ((.small 59), 1)]), 1)]))))))),
  (.step [((.small 2), 6), ((.small 73), 2)] (.step [((.small 2), 2), ((.small 5), 1), ((.small 11), 1), ((.lucas 3119 7 [((.small 2), 1), ((.small 1559), 1)]), 1)] (.step [((.small 47), 1), ((.lucas 33457 10 [((.small 2), 4), ((.small 3), 1), ((.small 17), 1), ((.small 41), 1)]), 1)] (.step [((.small 659), 1), ((.lucas 2437 2 [((.small 2), 2), ((.small 3), 1), ((.small 7), 1), ((.small 29), 1)]), 1)] (.prime (.lucas 1609079 17 [((.small 2), 1), ((.small 571), 1), ((.small 1409), 1)])))))),
  (.step [((.small 2), 2), ((.small 293), 2)] (.step [((.small 2), 3), ((.small 3), 2), ((.small 5), 3), ((.small 67), 1)] (.step [((.small 37), 2), ((.small 1511), 1)] (.prime (.lucas 2127383 5 [((.small 2), 1), ((.small 29), 1), ((.small 43), 1), ((.small 853), 1)]))))),
  (.step [((.small 2), 4), ((.small 3), 2), ((.small 7), 4)] (.step [((.small 2), 1), ((.lucas 564401 6 [((.small 2), 4), ((.small 5), 2), ((.small 17), 1), ((.small 83), 1)]), 1)] (.step [((.small 5), 1), ((.small 397), 1), ((.small 853), 1)] (.prime (.lucas 2039351 13 [((.small 2), 1), ((.small 5), 2), ((.lucas 40787 2 [((.small 2), 1), ((.lucas 20393 3 [((.small 2), 3), ((.lucas 2549 2 [((.small 2), 2), ((.small 7), 2), ((.small 13), 1)]), 1)]), 1)]), 1)]))))),
  (.step [((.small 2), 2), ((.small 5), 2), ((.small 59), 2)] (.step [((.small 2), 2), ((.small 3), 1), ((.lucas 64033 5 [((.small 2), 5), ((.small 3), 1), ((.small 23), 1), ((.small 29), 1)]), 1)] (.step [((.small 59), 1), ((.lucas 30389 2 [((.small 2), 2), ((.small 71), 1), ((.small 107), 1)]), 1)] (.step [((.small 79), 1), ((.lucas 23081 3 [((.small 2), 3), ((.small 5), 1), ((.small 577), 1)]), 1)] (.step [((.small 11), 1), ((.small 13), 1), ((.small 37), 1), ((.small 349), 1)] (.step [((.small 977), 1), ((.lucas 2287 19 [((.small 2), 1), ((.small 3), 2), ((.small 127), 1)]), 1)] (.step [((.small 61), 1), ((.lucas 36683 2 [((.small 2), 1), ((.lucas 18341 3 [((.small 2), 2), ((.small 5), 1), ((.small 7), 1), ((.small 131), 1)]), 1)]), 1)] (.prime (.lucas 2274407 5 [((.small 2), 1), ((.lucas 1137203 2 [((.small 2), 1), ((.small 11), 1), ((.lucas 51691 10 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 1723), 1)]), 1)]), 1)]))))))))),
  (.step [((.small 2), 8), ((.small 37), 2)] (.step [((.small 2), 7), ((.small 41), 1), ((.small 137), 1)] (.prime (.lucas 1477979 2 [((.small 2), 1), ((.lucas 738989 2 [((.small 2), 2), ((.small 239), 1), ((.small 773), 1)]), 1)])))),
  (.step [((.small 2), 2), ((.small 3), 6), ((.small 11), 2)] (.step [((.small 2), 1), ((.small 3), 1), ((.small 181), 1), ((.small 937), 1)] (.step [((.small 523), 1), ((.lucas 3917 2 [((.small 2), 2), ((.small 11), 1), ((.small 89), 1)]), 1)] (.prime (.lucas 2053031 7 [((.small 2), 1), ((.small 5), 1), ((.small 7), 1), ((.small 139), 1), ((.small 211), 1)]))))),
  (.step [((.small 2), 4), ((.small 149), 2)] (.step [((.small 2), 4), ((.small 3), 1), ((.small 5), 1), ((.lucas 2887 5 [((.small 2), 1), ((.small 3), 1), ((.small 13), 1), ((.small 37), 1)]), 1)] (.step [((.small 7), 1), ((.lucas 306953 3 [((.small 2), 3), ((.small 17), 1), ((.small 37), 1), ((.small 61), 1)]), 1)] (.step [((.small 263), 1), ((.lucas 9337 5 [((.small 2), 3), ((.small 3), 1), ((.small 389), 1)]), 1)] (.step [((.small 19), 1), ((.lucas 129749 2 [((.small 2), 2), ((.small 163), 1), ((.small 199), 1)]), 1)] (.step [((.small 11), 1), ((.small 17), 1), ((.lucas 13877 2 [((.small 2), 2), ((.lucas 3469 2 [((.small 2), 2), ((.small 3), 1), ((.small 17), 2)]), 1)]), 1)] (.step [((.small 67), 1), ((.lucas 44741 2 [((.small 2), 2), ((.small 5), 1), ((.lucas 2237 2 [((.small 2), 2), ((.small 13), 1), ((.small 43), 1)]), 1)]), 1)] (.step [((.small 5), 1), ((.small 13), 1), ((.lucas 46807 3 [((.small 2), 1), ((.small 3), 1), ((.small 29), 1), ((.small 269), 1)]), 1)] (.step [((.small 1021), 1), ((.lucas 3851 2 [((.small 2), 1), ((.small 5), 2), ((.small 7), 1), ((.small 11), 1)]), 1)] (.step [((.small 19), 1), ((.lucas 207197 2 [((.small 2), 2), ((.small 11), 1), ((.small 17), 1), ((.small 277), 1)]), 1)] (.prime (.lucas 4143959 7 [((.small 2), 1), ((.small 7), 1), ((.small 13), 1), ((.lucas 22769 3 [((.small 2), 4), ((.small 1423), 1)]), 1)])))))))))))),
  (.step [((.small 2), 2), ((.small 13), 2), ((.small 23), 2)] (.step [((.small 2), 3), ((.small 73), 1), ((.small 1213), 1)] (.step [((.small 17), 1), ((.small 31), 1), ((.lucas 2557 2 [((.small 2), 2), ((.small 3), 2), ((.small 71), 1)]), 1)] (.step [((.small 13), 1), ((.small 17), 1), ((.small 59), 1), ((.small 113), 1)] (.step [((.small 461), 1), ((.lucas 3739 7 [((.small 2), 1), ((.small 3), 1), ((.small 7), 1), ((.small 89), 1)]), 1)] (.step [((.small 19), 1), ((.small 211), 1), ((.small 431), 1)] (.prime (.lucas 1831679 11 [((.small 2), 1), ((.lucas 915839 11 [((.small 2), 1), ((.small 7), 1), ((.small 11), 1), ((.small 19), 1), ((.small 313), 1)]), 1)])))))))),
  (.step [((.small 2), 6), ((.small 3), 2), ((.small 5), 4)] (.step [((.small 2), 1), ((.small 3), 2), ((.small 5), 1), ((.lucas 14327 5 [((.small 2), 1), ((.small 13), 1), ((.small 19), 1), ((.small 29), 1)]), 1)] (.step [((.small 883), 1), ((.lucas 3797 2 [((.small 2), 2), ((.small 13), 1), ((.small 73), 1)]), 1)] (.step [((.small 7), 2), ((.small 11), 1), ((.lucas 6229 2 [((.small 2), 2), ((.small 3), 2), ((.small 173), 1)]), 1)] (.prime (.lucas 4261319 17 [((.small 2), 1), ((.small 29), 1), ((.lucas 73471 3 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 31), 1), ((.small 79), 1)]), 1)]))))))
]

private theorem check4 : checkList 2 572 certs4 = true := by decide


end OMA.P_Erdos409_t5

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m hlo hhi _ heven
  have hm_even : m % 2 = 0 := by
    rcases heven with ⟨k, hk⟩
    by_contra hodd
    have h1 : m % 2 = 1 := by omega
    have h2 : (m ^ 2) % 2 = 1 := by
      rw [sq, Nat.mul_mod, h1]
    omega
  by_cases h0 : m ≤ 480
  · have hlen : OMA.P_Erdos409_t5.certs0.length = 15 := rfl
    have hb := OMA.P_Erdos409_t5.checkList_bounded 2 452 OMA.P_Erdos409_t5.certs0 OMA.P_Erdos409_t5.check0 ((m - 452) / 2) (by omega)
    have heq : 452 + (m - 452) / 2 * 2 = m := by omega
    rw [heq] at hb
    exact hb
  by_cases h1 : m ≤ 510
  · have hlen : OMA.P_Erdos409_t5.certs1.length = 15 := rfl
    have hb := OMA.P_Erdos409_t5.checkList_bounded 2 482 OMA.P_Erdos409_t5.certs1 OMA.P_Erdos409_t5.check1 ((m - 482) / 2) (by omega)
    have heq : 482 + (m - 482) / 2 * 2 = m := by omega
    rw [heq] at hb
    exact hb
  by_cases h2 : m ≤ 540
  · have hlen : OMA.P_Erdos409_t5.certs2.length = 15 := rfl
    have hb := OMA.P_Erdos409_t5.checkList_bounded 2 512 OMA.P_Erdos409_t5.certs2 OMA.P_Erdos409_t5.check2 ((m - 512) / 2) (by omega)
    have heq : 512 + (m - 512) / 2 * 2 = m := by omega
    rw [heq] at hb
    exact hb
  by_cases h3 : m ≤ 570
  · have hlen : OMA.P_Erdos409_t5.certs3.length = 15 := rfl
    have hb := OMA.P_Erdos409_t5.checkList_bounded 2 542 OMA.P_Erdos409_t5.certs3 OMA.P_Erdos409_t5.check3 ((m - 542) / 2) (by omega)
    have heq : 542 + (m - 542) / 2 * 2 = m := by omega
    rw [heq] at hb
    exact hb
  · have hlen : OMA.P_Erdos409_t5.certs4.length = 15 := rfl
    have hb := OMA.P_Erdos409_t5.checkList_bounded 2 572 OMA.P_Erdos409_t5.certs4 OMA.P_Erdos409_t5.check4 ((m - 572) / 2) (by omega)
    have heq : 572 + (m - 572) / 2 * 2 = m := by omega
    rw [heq] at hb
    exact hb
