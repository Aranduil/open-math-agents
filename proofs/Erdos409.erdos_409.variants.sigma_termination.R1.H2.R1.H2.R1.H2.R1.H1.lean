import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1

namespace Erdos409StepAux

open Finset Function ArithmeticFunction

private def f (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 1

private lemma f_eq_sigma_sub_one (n : ℕ) : f n = ArithmeticFunction.sigma 1 n - 1 := by
  simp [f, ArithmeticFunction.sigma_apply]

private lemma f_prime {p : ℕ} (hp : p.Prime) : f p = p := by
  rw [f, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma le_f {n : ℕ} (hn : 2 ≤ n) : n ≤ f n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have h2 : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hle
  rw [f]
  omega

private lemma iterate_ge_two {n : ℕ} (hn : 2 ≤ n) : ∀ i, 2 ≤ f^[i] n
  | 0 => hn
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact le_trans (iterate_ge_two hn i) (le_f (iterate_ge_two hn i))

private lemma iterate_mono {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hij : i ≤ j) : f^[i] n ≤ f^[j] n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact le_trans (ih (Nat.le_add_right i k)) (le_f (iterate_ge_two hn (i + k)))

private lemma bounded_of_reach_prime {n : ℕ} (hn : 2 ≤ n) (h : ∃ k p, p.Prime ∧ f^[k] n = p) :
    ∃ B : ℕ, ∀ i : ℕ, f^[i] n ≤ B := by
  obtain ⟨k, p, hp, hkp⟩ := h
  refine ⟨p, fun i => ?_⟩
  by_cases hi : i ≤ k
  · calc f^[i] n ≤ f^[k] n := iterate_mono hn hi
      _ = p := hkp
  · have hki : k ≤ i := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
    rw [Nat.add_comm, Function.iterate_add_apply, hkp, Function.iterate_fixed (f_prime hp)]

-- Structural-recursion modular exponentiation (fast in Lean kernel)
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powModFuel_eq : ∀ fuel a e m, e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, he => by
    have : e = 0 := by omega
    subst this; simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [powModFuel_eq fuel a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [powModFuel_eq fuel a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

-- Structural-recursion bit-trie (O(24) kernel lookup, zero WF overhead)
private inductive NSet where
  | empty : NSet
  | node : Bool → NSet → NSet → NSet

private def NSet.memFuel : ℕ → NSet → ℕ → Bool
  | _, .empty, _ => false
  | 0, .node h _ _, n => if n = 0 then h else false
  | fuel + 1, .node h l r, n =>
    if n = 0 then h
    else if n % 2 = 0 then l.memFuel fuel (n / 2)
    else r.memFuel fuel (n / 2)

private def NSet.insertFuel : ℕ → NSet → ℕ → NSet
  | 0, .empty, n => if n = 0 then .node true .empty .empty else .empty
  | 0, .node h l r, n => if n = 0 then .node true l r else .node h l r
  | fuel + 1, .empty, n =>
    if n = 0 then .node true .empty .empty
    else if n % 2 = 0 then .node false (NSet.empty.insertFuel fuel (n / 2)) .empty
    else .node false .empty (NSet.empty.insertFuel fuel (n / 2))
  | fuel + 1, .node h l r, n =>
    if n = 0 then .node true l r
    else if n % 2 = 0 then .node h (l.insertFuel fuel (n / 2)) r
    else .node h l (r.insertFuel fuel (n / 2))

private lemma NSet.memFuel_empty (fuel y : ℕ) : NSet.empty.memFuel fuel y = false := by
  cases fuel <;> rfl

private lemma NSet.memFuel_insertFuel :
    ∀ fuel (s : NSet) x y, x < 2 ^ fuel → y < 2 ^ fuel →
      (s.insertFuel fuel x).memFuel fuel y = (y == x || s.memFuel fuel y)
  | 0, s, x, y, hx, hy => by
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    cases s <;> simp [NSet.insertFuel, NSet.memFuel]
  | fuel + 1, s, x, y, hx, hy => by
    have hx2 : x / 2 < 2 ^ fuel := by rw [pow_succ] at hx; omega
    have hy2 : y / 2 < 2 ^ fuel := by rw [pow_succ] at hy; omega
    cases s with
    | empty =>
      unfold NSet.insertFuel
      split_ifs with hx0 hx_even
      · subst hx0
        unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp
        · simp [hy0, NSet.memFuel_empty]
      · unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp [Ne.symm hx0]
        · simp only [hy0, ↓reduceIte]
          by_cases hy_even : y % 2 = 0
          · simp only [hy_even, ↓reduceIte]
            rw [NSet.memFuel_insertFuel fuel .empty (x / 2) (y / 2) hx2 hy2, NSet.memFuel_empty, Bool.or_false]
            by_cases h : y = x
            · subst h; simp
            · have hne : y / 2 ≠ x / 2 := by omega
              simp [h, hne]
          · simp only [hy_even, ↓reduceIte, NSet.memFuel_empty, Bool.or_false]
            have : y ≠ x := by omega
            simp [this]
      · unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp [Ne.symm hx0]
        · simp only [hy0, ↓reduceIte]
          by_cases hy_even : y % 2 = 0
          · simp only [hy_even, ↓reduceIte, NSet.memFuel_empty, Bool.or_false]
            have : y ≠ x := by omega
            simp [this]
          · simp only [hy_even, ↓reduceIte]
            rw [NSet.memFuel_insertFuel fuel .empty (x / 2) (y / 2) hx2 hy2, NSet.memFuel_empty, Bool.or_false]
            by_cases h : y = x
            · subst h; simp
            · have hne : y / 2 ≠ x / 2 := by omega
              simp [h, hne]
    | node h l r =>
      unfold NSet.insertFuel
      split_ifs with hx0 hx_even
      · subst hx0
        unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp
        · simp [hy0]
      · unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp [Ne.symm hx0]
        · simp only [hy0, ↓reduceIte]
          by_cases hy_even : y % 2 = 0
          · simp only [hy_even, ↓reduceIte, NSet.memFuel_insertFuel fuel l (x / 2) (y / 2) hx2 hy2]
            have : (y / 2 == x / 2) = (y == x) := by
              by_cases h : y = x
              · subst h; simp
              · have hne : y / 2 ≠ x / 2 := by omega
                simp [h, hne]
            rw [this]
          · simp only [hy_even, ↓reduceIte]
            have : y ≠ x := by omega
            simp [this]
      · unfold NSet.memFuel
        by_cases hy0 : y = 0
        · subst hy0; simp [Ne.symm hx0]
        · simp only [hy0, ↓reduceIte]
          by_cases hy_even : y % 2 = 0
          · simp only [hy_even, ↓reduceIte]
            have : y ≠ x := by omega
            simp [this]
          · simp only [hy_even, ↓reduceIte, NSet.memFuel_insertFuel fuel r (x / 2) (y / 2) hx2 hy2]
            have : (y / 2 == x / 2) = (y == x) := by
              by_cases h : y = x
              · subst h; simp
              · have hne : y / 2 ≠ x / 2 := by omega
                simp [h, hne]
            rw [this]

private def FUEL : ℕ := 24
private def LIMIT : ℕ := 2 ^ FUEL

-- Lucas primality soundness
private def listProdPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * listProdPow rest

private lemma prime_of_lucas {p a : ℕ} (hp2 : 2 ≤ p) (hplt : p < LIMIT)
    (h1 : powModFuel FUEL a (p - 1) p = 1)
    (facs : List (ℕ × ℕ))
    (hfac_prod : listProdPow facs = p - 1)
    (hfac_prime : ∀ pe ∈ facs, pe.1.Prime)
    (hfac_test : ∀ pe ∈ facs, powModFuel FUEL a ((p - 1) / pe.1) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  rw [powModFuel_eq FUEL a (p - 1) p (by unfold LIMIT at hplt; omega)] at h1
  have hcop : Nat.Coprime a p := by
    have hmul : a * a ^ (p - 2) ≡ 1 [MOD p] := by
      have : a * a ^ (p - 2) = a ^ (p - 1) := by
        rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
      rw [this, Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    exact Nat.coprime_of_mul_modEq_one (a ^ (p - 2)) hmul
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_val : (u : ZMod p) = (a : ZMod p) := ZMod.coe_unitOfCoprime a hcop
  have hu_pow : u ^ (p - 1) = 1 := by
    ext
    push_cast
    rw [hu_val, ← Nat.cast_pow]
    have hmeq : a ^ (p - 1) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hmeq
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm2 : 2 ≤ m := by nlinarith
    obtain ⟨q, hq_prime, hq_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hq_dvd_pm1 : q ∣ p - 1 := by rw [hm]; exact dvd_mul_of_dvd_right hq_dvd_m _
    have hq_mem : ∃ pe ∈ facs, pe.1 = q := by
      rw [← hfac_prod] at hq_dvd_pm1
      clear hfac_prod hfac_test
      induction facs with
      | nil =>
        simp [listProdPow] at hq_dvd_pm1
        exact absurd hq_dvd_pm1 hq_prime.ne_one
      | cons pe rest ih =>
        simp only [listProdPow] at hq_dvd_pm1
        rcases hq_prime.dvd_mul.mp hq_dvd_pm1 with hq1 | hq2
        · have hq_dvd_p1 := hq_prime.dvd_of_dvd_pow hq1
          have hp1 : pe.1.Prime := hfac_prime pe (by simp)
          exact ⟨pe, by simp, (hp1.dvd_iff_eq hq_prime.ne_one).mp hq_dvd_p1⟩
        · obtain ⟨pe', hmem', heq'⟩ := ih (fun x hx => hfac_prime x (by simp [hx])) hq2
          exact ⟨pe', by simp [hmem'], heq'⟩
    obtain ⟨pe, hpe_mem, hpe_eq⟩ := hq_mem
    have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hq_dvd_m
      have : (p - 1) / q = orderOf u * r := by
        rw [hm, hr, ← mul_assoc, mul_comm (orderOf u) q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
      rw [this]
      exact dvd_mul_right _ _
    have hu_div : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hmod1 : a ^ ((p - 1) / q) % p = 1 := by
      have hc : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        have h1' : ((u ^ ((p - 1) / q) : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) := by rw [hu_div]; rfl
        push_cast at h1'
        rw [hu_val, ← Nat.cast_pow] at h1'
        simpa using h1'
      have hmeq : a ^ ((p - 1) / q) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ 1 p).mp hc
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmeq
      exact hmeq
    have htest := hfac_test pe hpe_mem
    have hdiv_lt : (p - 1) / q < 2 ^ FUEL := lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold LIMIT at hplt; omega)
    rw [hpe_eq, powModFuel_eq FUEL a ((p - 1) / q) p hdiv_lt] at htest
    exact htest hmod1
  have hle : p - 1 ≤ p.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  by_contra hnp
  obtain ⟨d, hd_dvd, hd2, hdp⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · rintro rfl
      have h1 : x ∣ 1 := (Nat.dvd_gcd hd_dvd (dvd_refl x)).trans (by rw [Nat.Coprime.gcd_eq_one hx.2])
      have := Nat.dvd_one.mp h1
      omega
    · rintro rfl
      have : p.Coprime 0 := hx.2
      rw [Nat.coprime_zero_right] at this
      omega
  have hcard : p.totient ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have hd_mem : d ∈ (Finset.range p).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  have h0_mem : 0 ∈ Finset.range p := by simp; omega
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  omega

private def checkPrimeTable (s : NSet) : List (ℕ × ℕ × List (ℕ × ℕ)) → Option NSet
  | [] => some s
  | (p, a, facs) :: rest =>
    if 2 ≤ p && p < LIMIT && powModFuel FUEL a (p - 1) p == 1 && listProdPow facs == p - 1 &&
       facs.all (fun pe => pe.1 < LIMIT && s.memFuel FUEL pe.1 && powModFuel FUEL a ((p - 1) / pe.1) p != 1) then
      checkPrimeTable (s.insertFuel FUEL p) rest
    else none

private lemma checkPrimeTable_sound (s : NSet) (entries : List (ℕ × ℕ × List (ℕ × ℕ))) (s' : NSet)
    (hs : ∀ x < LIMIT, s.memFuel FUEL x = true → x.Prime)
    (hcheck : checkPrimeTable s entries = some s') :
    ∀ x < LIMIT, s'.memFuel FUEL x = true → x.Prime := by
  induction entries generalizing s with
  | nil =>
    simp [checkPrimeTable] at hcheck
    subst hcheck; exact hs
  | cons entry rest ih =>
    rcases entry with ⟨p, a, facs⟩
    unfold checkPrimeTable at hcheck
    split_ifs at hcheck with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨hp2, hplt⟩, h1⟩, hprod⟩, hall⟩
      have hp : p.Prime := prime_of_lucas hp2 hplt h1 facs hprod
        (fun pe hpe => hs pe.1 (hall pe hpe).1.1 (hall pe hpe).1.2)
        (fun pe hpe => (hall pe hpe).2)
      refine ih (s.insertFuel FUEL p) (fun x hxlt hx => ?_) hcheck
      rw [NSet.memFuel_insertFuel FUEL s p x hplt hxlt] at hx
      simp only [Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact hs x hxlt hx

-- Sigma_1 factorization soundness
private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p ^ (e + 1) + sigmaPow p e

private lemma sigmaPow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaPow p e = ArithmeticFunction.sigma 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih =>
    rw [Finset.sum_range_succ, ← ih, sigmaPow, Nat.add_comm]

private def listSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => sigmaPow p e * listSigma rest

private def strictlyInc (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: rest => lo < p && strictlyInc p rest

private lemma coprime_of_strictlyInc {lo p : ℕ} (hp : p.Prime) (hlo : p ≤ lo)
    (rest : List (ℕ × ℕ)) (hinc : strictlyInc lo rest = true)
    (hpr : ∀ pe ∈ rest, pe.1.Prime) :
    Nat.Coprime p (listProdPow rest) := by
  induction rest generalizing lo with
  | nil => simp [listProdPow]
  | cons pe tail ih =>
    rcases pe with ⟨q, e⟩
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    simp only [listProdPow]
    have hq : q.Prime := hpr (q, e) (by simp)
    have hpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have := (hq.dvd_iff_eq hp.ne_one).mp hd; omega)
    exact (hpq.pow_right e).mul_right (ih (by omega) hinc.2 (fun x hx => hpr x (by simp [hx])))

private lemma sigma_listProdPow (lo : ℕ) (facs : List (ℕ × ℕ))
    (hinc : strictlyInc lo facs = true)
    (hpr : ∀ pe ∈ facs, pe.1.Prime) :
    ArithmeticFunction.sigma 1 (listProdPow facs) = listSigma facs := by
  induction facs generalizing lo with
  | nil => simp [listProdPow, listSigma]
  | cons pe tail ih =>
    rcases pe with ⟨p, e⟩
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    simp only [listProdPow, listSigma]
    have hp : p.Prime := hpr (p, e) (by simp)
    have hcop : Nat.Coprime (p ^ e) (listProdPow tail) :=
      (coprime_of_strictlyInc hp (le_refl p) tail hinc.2 (fun x hx => hpr x (by simp [hx]))).pow_left e
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ← sigmaPow_eq hp e, ih p hinc.2 (fun x hx => hpr x (by simp [hx]))]

private def checkDag (pSet rSet : NSet) : List (ℕ × Option (ℕ × List (ℕ × ℕ))) → Option NSet
  | [] => some rSet
  | (n, none) :: rest =>
    if n < LIMIT && pSet.memFuel FUEL n then checkDag pSet (rSet.insertFuel FUEL n) rest else none
  | (n, some (nxt, facs)) :: rest =>
    if n < LIMIT && nxt < LIMIT && rSet.memFuel FUEL nxt && strictlyInc 0 facs &&
       facs.all (fun pe => pe.1 < LIMIT && pSet.memFuel FUEL pe.1) &&
       listProdPow facs == n && listSigma facs - 1 == nxt then
      checkDag pSet (rSet.insertFuel FUEL n) rest
    else none

private lemma checkDag_sound (pSet rSet : NSet) (entries : List (ℕ × Option (ℕ × List (ℕ × ℕ)))) (rSet' : NSet)
    (hpSet : ∀ x < LIMIT, pSet.memFuel FUEL x = true → x.Prime)
    (hrSet : ∀ x < LIMIT, rSet.memFuel FUEL x = true → ∃ k p, p.Prime ∧ f^[k] x = p)
    (hcheck : checkDag pSet rSet entries = some rSet') :
    ∀ x < LIMIT, rSet'.memFuel FUEL x = true → ∃ k p, p.Prime ∧ f^[k] x = p := by
  induction entries generalizing rSet with
  | nil =>
    simp [checkDag] at hcheck; subst hcheck; exact hrSet
  | cons entry rest ih =>
    rcases entry with ⟨n, opt⟩
    cases opt with
    | none =>
      unfold checkDag at hcheck
      split_ifs at hcheck with hmem
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
        refine ih (rSet.insertFuel FUEL n) (fun x hxlt hx => ?_) hcheck
        rw [NSet.memFuel_insertFuel FUEL rSet n x hmem.1 hxlt] at hx
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx
        · exact ⟨0, x, hpSet x hmem.1 hmem.2, rfl⟩
        · exact hrSet x hxlt hx
    | some pair =>
      rcases pair with ⟨nxt, facs⟩
      unfold checkDag at hcheck
      split_ifs at hcheck with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hnlt, hnxtlt⟩, hnxt⟩, hinc⟩, hall⟩, hprod⟩, hsig⟩
        have hfn : f n = nxt := by
          rw [f_eq_sigma_sub_one, ← hprod,
              sigma_listProdPow 0 facs hinc (fun pe hpe => hpSet pe.1 (hall pe hpe).1 (hall pe hpe).2), hsig]
        obtain ⟨k, p, hp, hkp⟩ := hrSet nxt hnxtlt hnxt
        refine ih (rSet.insertFuel FUEL n) (fun x hxlt hx => ?_) hcheck
        rw [NSet.memFuel_insertFuel FUEL rSet n x hnlt hxlt] at hx
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx
        · exact ⟨k + 1, p, hp, by rw [Function.iterate_succ_apply, hfn, hkp]⟩
        · exact hrSet x hxlt hx

private def checkRange (rSet : NSet) : ℕ → Bool
  | 0 => true
  | k + 1 => rSet.memFuel FUEL ((302 + 2 * k) ^ 2) && checkRange rSet k

private lemma checkRange_sound (rSet : NSet) (N : ℕ) (h : checkRange rSet N = true) :
    ∀ k < N, rSet.memFuel FUEL ((302 + 2 * k) ^ 2) = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hkn : k = N
    · subst hkn; exact h.1
    · exact ih h.2 k (by omega)

private def primeTable_0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (17, 3, [(2, 4)]),
  (19, 2, [(2, 1), (3, 2)]),
  (23, 5, [(2, 1), (11, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)]),
  (37, 2, [(2, 2), (3, 2)]),
  (41, 6, [(2, 3), (5, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (59, 2, [(2, 1), (29, 1)]),
  (61, 2, [(2, 2), (3, 1), (5, 1)]),
  (67, 2, [(2, 1), (3, 1), (11, 1)]),
  (71, 7, [(2, 1), (5, 1), (7, 1)]),
  (73, 5, [(2, 3), (3, 2)]),
  (79, 3, [(2, 1), (3, 1), (13, 1)]),
  (83, 2, [(2, 1), (41, 1)]),
  (89, 3, [(2, 3), (11, 1)]),
  (97, 5, [(2, 5), (3, 1)]),
  (101, 2, [(2, 2), (5, 2)]),
  (103, 5, [(2, 1), (3, 1), (17, 1)]),
  (107, 2, [(2, 1), (53, 1)]),
  (109, 6, [(2, 2), (3, 3)]),
  (113, 3, [(2, 4), (7, 1)]),
  (127, 3, [(2, 1), (3, 2), (7, 1)]),
  (131, 2, [(2, 1), (5, 1), (13, 1)]),
  (137, 3, [(2, 3), (17, 1)]),
  (139, 2, [(2, 1), (3, 1), (23, 1)]),
  (149, 2, [(2, 2), (37, 1)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (157, 5, [(2, 2), (3, 1), (13, 1)]),
  (163, 2, [(2, 1), (3, 4)]),
  (167, 5, [(2, 1), (83, 1)]),
  (173, 2, [(2, 2), (43, 1)]),
  (179, 2, [(2, 1), (89, 1)]),
  (181, 2, [(2, 2), (3, 2), (5, 1)]),
  (191, 19, [(2, 1), (5, 1), (19, 1)]),
  (193, 5, [(2, 6), (3, 1)]),
  (197, 2, [(2, 2), (7, 2)]),
  (199, 3, [(2, 1), (3, 2), (11, 1)]),
  (211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (223, 3, [(2, 1), (3, 1), (37, 1)]),
  (227, 2, [(2, 1), (113, 1)]),
  (229, 6, [(2, 2), (3, 1), (19, 1)]),
  (233, 3, [(2, 3), (29, 1)]),
  (239, 7, [(2, 1), (7, 1), (17, 1)]),
  (241, 7, [(2, 4), (3, 1), (5, 1)]),
  (251, 6, [(2, 1), (5, 3)]),
  (257, 3, [(2, 8)]),
  (263, 5, [(2, 1), (131, 1)]),
  (269, 2, [(2, 2), (67, 1)]),
  (271, 6, [(2, 1), (3, 3), (5, 1)]),
  (277, 5, [(2, 2), (3, 1), (23, 1)]),
  (281, 3, [(2, 3), (5, 1), (7, 1)]),
  (283, 3, [(2, 1), (3, 1), (47, 1)]),
  (293, 2, [(2, 2), (73, 1)]),
  (307, 5, [(2, 1), (3, 2), (17, 1)]),
  (311, 17, [(2, 1), (5, 1), (31, 1)]),
  (313, 10, [(2, 3), (3, 1), (13, 1)]),
  (317, 2, [(2, 2), (79, 1)]),
  (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (337, 10, [(2, 4), (3, 1), (7, 1)]),
  (347, 2, [(2, 1), (173, 1)]),
  (349, 2, [(2, 2), (3, 1), (29, 1)]),
  (353, 3, [(2, 5), (11, 1)]),
  (359, 7, [(2, 1), (179, 1)]),
  (367, 6, [(2, 1), (3, 1), (61, 1)]),
  (373, 2, [(2, 2), (3, 1), (31, 1)]),
  (379, 2, [(2, 1), (3, 3), (7, 1)]),
  (383, 5, [(2, 1), (191, 1)]),
  (389, 2, [(2, 2), (97, 1)]),
  (397, 5, [(2, 2), (3, 2), (11, 1)]),
  (401, 3, [(2, 4), (5, 2)]),
  (409, 21, [(2, 3), (3, 1), (17, 1)]),
  (419, 2, [(2, 1), (11, 1), (19, 1)]),
  (421, 2, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (431, 7, [(2, 1), (5, 1), (43, 1)]),
  (433, 5, [(2, 4), (3, 3)]),
  (439, 15, [(2, 1), (3, 1), (73, 1)]),
  (443, 2, [(2, 1), (13, 1), (17, 1)]),
  (449, 3, [(2, 6), (7, 1)]),
  (461, 2, [(2, 2), (5, 1), (23, 1)]),
  (463, 3, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (467, 2, [(2, 1), (233, 1)]),
  (479, 13, [(2, 1), (239, 1)]),
  (487, 3, [(2, 1), (3, 5)]),
  (491, 2, [(2, 1), (5, 1), (7, 2)]),
  (499, 7, [(2, 1), (3, 1), (83, 1)]),
  (503, 5, [(2, 1), (251, 1)]),
  (509, 2, [(2, 2), (127, 1)]),
  (521, 3, [(2, 3), (5, 1), (13, 1)]),
  (523, 2, [(2, 1), (3, 2), (29, 1)]),
  (541, 2, [(2, 2), (3, 3), (5, 1)]),
  (547, 2, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (557, 2, [(2, 2), (139, 1)])
]

private def primeTable_1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (563, 2, [(2, 1), (281, 1)]),
  (569, 3, [(2, 3), (71, 1)]),
  (571, 3, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (577, 5, [(2, 6), (3, 2)]),
  (587, 2, [(2, 1), (293, 1)]),
  (593, 3, [(2, 4), (37, 1)]),
  (599, 7, [(2, 1), (13, 1), (23, 1)]),
  (601, 7, [(2, 3), (3, 1), (5, 2)]),
  (607, 3, [(2, 1), (3, 1), (101, 1)]),
  (613, 2, [(2, 2), (3, 2), (17, 1)]),
  (617, 3, [(2, 3), (7, 1), (11, 1)]),
  (619, 2, [(2, 1), (3, 1), (103, 1)]),
  (631, 3, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (641, 3, [(2, 7), (5, 1)]),
  (643, 11, [(2, 1), (3, 1), (107, 1)]),
  (647, 5, [(2, 1), (17, 1), (19, 1)]),
  (653, 2, [(2, 2), (163, 1)]),
  (659, 2, [(2, 1), (7, 1), (47, 1)]),
  (661, 2, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (673, 5, [(2, 5), (3, 1), (7, 1)]),
  (677, 2, [(2, 2), (13, 2)]),
  (683, 5, [(2, 1), (11, 1), (31, 1)]),
  (701, 2, [(2, 2), (5, 2), (7, 1)]),
  (709, 2, [(2, 2), (3, 1), (59, 1)]),
  (719, 11, [(2, 1), (359, 1)]),
  (727, 5, [(2, 1), (3, 1), (11, 2)]),
  (733, 6, [(2, 2), (3, 1), (61, 1)]),
  (739, 3, [(2, 1), (3, 2), (41, 1)]),
  (743, 5, [(2, 1), (7, 1), (53, 1)]),
  (751, 3, [(2, 1), (3, 1), (5, 3)]),
  (757, 2, [(2, 2), (3, 3), (7, 1)]),
  (761, 6, [(2, 3), (5, 1), (19, 1)]),
  (769, 11, [(2, 8), (3, 1)]),
  (773, 2, [(2, 2), (193, 1)]),
  (787, 2, [(2, 1), (3, 1), (131, 1)]),
  (797, 2, [(2, 2), (199, 1)]),
  (809, 3, [(2, 3), (101, 1)]),
  (811, 3, [(2, 1), (3, 4), (5, 1)]),
  (821, 2, [(2, 2), (5, 1), (41, 1)]),
  (823, 3, [(2, 1), (3, 1), (137, 1)]),
  (829, 2, [(2, 2), (3, 2), (23, 1)]),
  (839, 11, [(2, 1), (419, 1)]),
  (853, 2, [(2, 2), (3, 1), (71, 1)]),
  (863, 5, [(2, 1), (431, 1)]),
  (877, 2, [(2, 2), (3, 1), (73, 1)]),
  (881, 3, [(2, 4), (5, 1), (11, 1)]),
  (883, 2, [(2, 1), (3, 2), (7, 2)]),
  (887, 5, [(2, 1), (443, 1)]),
  (907, 2, [(2, 1), (3, 1), (151, 1)]),
  (911, 17, [(2, 1), (5, 1), (7, 1), (13, 1)]),
  (919, 7, [(2, 1), (3, 3), (17, 1)]),
  (929, 3, [(2, 5), (29, 1)]),
  (937, 5, [(2, 3), (3, 2), (13, 1)]),
  (947, 2, [(2, 1), (11, 1), (43, 1)]),
  (953, 3, [(2, 3), (7, 1), (17, 1)]),
  (967, 5, [(2, 1), (3, 1), (7, 1), (23, 1)]),
  (971, 6, [(2, 1), (5, 1), (97, 1)]),
  (977, 3, [(2, 4), (61, 1)]),
  (991, 6, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (997, 7, [(2, 2), (3, 1), (83, 1)]),
  (1009, 11, [(2, 4), (3, 2), (7, 1)]),
  (1013, 3, [(2, 2), (11, 1), (23, 1)]),
  (1019, 2, [(2, 1), (509, 1)]),
  (1021, 10, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (1031, 14, [(2, 1), (5, 1), (103, 1)]),
  (1039, 3, [(2, 1), (3, 1), (173, 1)]),
  (1051, 7, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (1061, 2, [(2, 2), (5, 1), (53, 1)]),
  (1063, 3, [(2, 1), (3, 2), (59, 1)]),
  (1069, 6, [(2, 2), (3, 1), (89, 1)]),
  (1087, 3, [(2, 1), (3, 1), (181, 1)]),
  (1091, 2, [(2, 1), (5, 1), (109, 1)]),
  (1093, 5, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (1097, 3, [(2, 3), (137, 1)]),
  (1103, 5, [(2, 1), (19, 1), (29, 1)]),
  (1109, 2, [(2, 2), (277, 1)]),
  (1117, 2, [(2, 2), (3, 2), (31, 1)]),
  (1123, 2, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (1129, 11, [(2, 3), (3, 1), (47, 1)]),
  (1151, 17, [(2, 1), (5, 2), (23, 1)]),
  (1153, 5, [(2, 7), (3, 2)]),
  (1171, 2, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (1181, 7, [(2, 2), (5, 1), (59, 1)]),
  (1193, 3, [(2, 3), (149, 1)]),
  (1201, 11, [(2, 4), (3, 1), (5, 2)]),
  (1213, 2, [(2, 2), (3, 1), (101, 1)]),
  (1217, 3, [(2, 6), (19, 1)]),
  (1223, 5, [(2, 1), (13, 1), (47, 1)]),
  (1231, 3, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (1249, 7, [(2, 5), (3, 1), (13, 1)]),
  (1259, 2, [(2, 1), (17, 1), (37, 1)]),
  (1277, 2, [(2, 2), (11, 1), (29, 1)]),
  (1279, 3, [(2, 1), (3, 2), (71, 1)]),
  (1283, 2, [(2, 1), (641, 1)]),
  (1289, 6, [(2, 3), (7, 1), (23, 1)]),
  (1291, 2, [(2, 1), (3, 1), (5, 1), (43, 1)]),
  (1297, 10, [(2, 4), (3, 4)]),
  (1307, 2, [(2, 1), (653, 1)]),
  (1319, 13, [(2, 1), (659, 1)]),
  (1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)])
]

private def primeTable_2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1367, 5, [(2, 1), (683, 1)]),
  (1381, 2, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (1399, 13, [(2, 1), (3, 1), (233, 1)]),
  (1409, 3, [(2, 7), (11, 1)]),
  (1423, 3, [(2, 1), (3, 2), (79, 1)]),
  (1447, 3, [(2, 1), (3, 1), (241, 1)]),
  (1451, 2, [(2, 1), (5, 2), (29, 1)]),
  (1453, 2, [(2, 2), (3, 1), (11, 2)]),
  (1459, 3, [(2, 1), (3, 6)]),
  (1471, 6, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (1481, 3, [(2, 3), (5, 1), (37, 1)]),
  (1487, 5, [(2, 1), (743, 1)]),
  (1489, 14, [(2, 4), (3, 1), (31, 1)]),
  (1499, 2, [(2, 1), (7, 1), (107, 1)]),
  (1511, 11, [(2, 1), (5, 1), (151, 1)]),
  (1531, 2, [(2, 1), (3, 2), (5, 1), (17, 1)]),
  (1559, 19, [(2, 1), (19, 1), (41, 1)]),
  (1567, 3, [(2, 1), (3, 3), (29, 1)]),
  (1571, 2, [(2, 1), (5, 1), (157, 1)]),
  (1579, 3, [(2, 1), (3, 1), (263, 1)]),
  (1597, 11, [(2, 2), (3, 1), (7, 1), (19, 1)]),
  (1619, 2, [(2, 1), (809, 1)]),
  (1627, 3, [(2, 1), (3, 1), (271, 1)]),
  (1637, 2, [(2, 2), (409, 1)]),
  (1663, 3, [(2, 1), (3, 1), (277, 1)]),
  (1667, 2, [(2, 1), (7, 2), (17, 1)]),
  (1669, 2, [(2, 2), (3, 1), (139, 1)]),
  (1693, 2, [(2, 2), (3, 2), (47, 1)]),
  (1709, 3, [(2, 2), (7, 1), (61, 1)]),
  (1723, 3, [(2, 1), (3, 1), (7, 1), (41, 1)]),
  (1747, 2, [(2, 1), (3, 2), (97, 1)]),
  (1753, 7, [(2, 3), (3, 1), (73, 1)]),
  (1777, 5, [(2, 4), (3, 1), (37, 1)]),
  (1789, 6, [(2, 2), (3, 1), (149, 1)]),
  (1823, 5, [(2, 1), (911, 1)]),
  (1831, 3, [(2, 1), (3, 1), (5, 1), (61, 1)]),
  (1871, 14, [(2, 1), (5, 1), (11, 1), (17, 1)]),
  (1873, 10, [(2, 4), (3, 2), (13, 1)]),
  (1879, 6, [(2, 1), (3, 1), (313, 1)]),
  (1901, 2, [(2, 2), (5, 2), (19, 1)]),
  (1913, 3, [(2, 3), (239, 1)]),
  (1931, 2, [(2, 1), (5, 1), (193, 1)]),
  (1951, 3, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (1987, 2, [(2, 1), (3, 1), (331, 1)]),
  (1997, 2, [(2, 2), (499, 1)]),
  (1999, 3, [(2, 1), (3, 3), (37, 1)]),
  (2011, 3, [(2, 1), (3, 1), (5, 1), (67, 1)]),
  (2017, 5, [(2, 5), (3, 2), (7, 1)]),
  (2029, 2, [(2, 2), (3, 1), (13, 2)]),
  (2069, 2, [(2, 2), (11, 1), (47, 1)]),
  (2111, 7, [(2, 1), (5, 1), (211, 1)]),
  (2129, 3, [(2, 4), (7, 1), (19, 1)]),
  (2131, 2, [(2, 1), (3, 1), (5, 1), (71, 1)]),
  (2137, 10, [(2, 3), (3, 1), (89, 1)]),
  (2141, 2, [(2, 2), (5, 1), (107, 1)]),
  (2153, 3, [(2, 3), (269, 1)]),
  (2203, 5, [(2, 1), (3, 1), (367, 1)]),
  (2207, 5, [(2, 1), (1103, 1)]),
  (2213, 2, [(2, 2), (7, 1), (79, 1)]),
  (2237, 2, [(2, 2), (13, 1), (43, 1)]),
  (2251, 7, [(2, 1), (3, 2), (5, 3)]),
  (2269, 2, [(2, 2), (3, 4), (7, 1)]),
  (2273, 3, [(2, 5), (71, 1)]),
  (2287, 19, [(2, 1), (3, 2), (127, 1)]),
  (2293, 2, [(2, 2), (3, 1), (191, 1)]),
  (2309, 2, [(2, 2), (577, 1)]),
  (2333, 2, [(2, 2), (11, 1), (53, 1)]),
  (2339, 2, [(2, 1), (7, 1), (167, 1)]),
  (2351, 13, [(2, 1), (5, 2), (47, 1)]),
  (2357, 2, [(2, 2), (19, 1), (31, 1)]),
  (2389, 2, [(2, 2), (3, 1), (199, 1)]),
  (2393, 3, [(2, 3), (13, 1), (23, 1)]),
  (2411, 6, [(2, 1), (5, 1), (241, 1)]),
  (2417, 3, [(2, 4), (151, 1)]),
  (2437, 2, [(2, 2), (3, 1), (7, 1), (29, 1)]),
  (2441, 6, [(2, 3), (5, 1), (61, 1)]),
  (2467, 2, [(2, 1), (3, 2), (137, 1)]),
  (2477, 2, [(2, 2), (619, 1)]),
  (2539, 2, [(2, 1), (3, 3), (47, 1)]),
  (2543, 5, [(2, 1), (31, 1), (41, 1)]),
  (2549, 2, [(2, 2), (7, 2), (13, 1)]),
  (2557, 2, [(2, 2), (3, 2), (71, 1)]),
  (2621, 2, [(2, 2), (5, 1), (131, 1)]),
  (2633, 3, [(2, 3), (7, 1), (47, 1)]),
  (2659, 2, [(2, 1), (3, 1), (443, 1)]),
  (2663, 5, [(2, 1), (11, 3)]),
  (2683, 2, [(2, 1), (3, 2), (149, 1)]),
  (2687, 5, [(2, 1), (17, 1), (79, 1)]),
  (2693, 2, [(2, 2), (673, 1)]),
  (2699, 2, [(2, 1), (19, 1), (71, 1)]),
  (2707, 2, [(2, 1), (3, 1), (11, 1), (41, 1)]),
  (2711, 7, [(2, 1), (5, 1), (271, 1)]),
  (2713, 5, [(2, 3), (3, 1), (113, 1)]),
  (2719, 3, [(2, 1), (3, 2), (151, 1)]),
  (2729, 3, [(2, 3), (11, 1), (31, 1)]),
  (2741, 2, [(2, 2), (5, 1), (137, 1)]),
  (2753, 3, [(2, 6), (43, 1)]),
  (2789, 2, [(2, 2), (17, 1), (41, 1)]),
  (2791, 6, [(2, 1), (3, 2), (5, 1), (31, 1)]),
  (2801, 3, [(2, 4), (5, 2), (7, 1)])
]

private def primeTable_3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2803, 2, [(2, 1), (3, 1), (467, 1)]),
  (2819, 2, [(2, 1), (1409, 1)]),
  (2833, 5, [(2, 4), (3, 1), (59, 1)]),
  (2837, 2, [(2, 2), (709, 1)]),
  (2851, 2, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (2887, 5, [(2, 1), (3, 1), (13, 1), (37, 1)]),
  (2909, 2, [(2, 2), (727, 1)]),
  (2927, 5, [(2, 1), (7, 1), (11, 1), (19, 1)]),
  (2963, 2, [(2, 1), (1481, 1)]),
  (2971, 10, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (3011, 2, [(2, 1), (5, 1), (7, 1), (43, 1)]),
  (3041, 3, [(2, 5), (5, 1), (19, 1)]),
  (3119, 7, [(2, 1), (1559, 1)]),
  (3137, 3, [(2, 6), (7, 2)]),
  (3187, 2, [(2, 1), (3, 3), (59, 1)]),
  (3257, 3, [(2, 3), (11, 1), (37, 1)]),
  (3361, 22, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (3371, 2, [(2, 1), (5, 1), (337, 1)]),
  (3391, 3, [(2, 1), (3, 1), (5, 1), (113, 1)]),
  (3413, 2, [(2, 2), (853, 1)]),
  (3463, 3, [(2, 1), (3, 1), (577, 1)]),
  (3469, 2, [(2, 2), (3, 1), (17, 2)]),
  (3533, 2, [(2, 2), (883, 1)]),
  (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
  (3559, 3, [(2, 1), (3, 1), (593, 1)]),
  (3583, 3, [(2, 1), (3, 2), (199, 1)]),
  (3593, 3, [(2, 3), (449, 1)]),
  (3637, 2, [(2, 2), (3, 2), (101, 1)]),
  (3701, 2, [(2, 2), (5, 2), (37, 1)]),
  (3709, 2, [(2, 2), (3, 2), (103, 1)]),
  (3739, 7, [(2, 1), (3, 1), (7, 1), (89, 1)]),
  (3761, 3, [(2, 4), (5, 1), (47, 1)]),
  (3797, 2, [(2, 2), (13, 1), (73, 1)]),
  (3851, 2, [(2, 1), (5, 2), (7, 1), (11, 1)]),
  (3863, 5, [(2, 1), (1931, 1)]),
  (3881, 13, [(2, 3), (5, 1), (97, 1)]),
  (3889, 11, [(2, 4), (3, 5)]),
  (3917, 2, [(2, 2), (11, 1), (89, 1)]),
  (3919, 3, [(2, 1), (3, 1), (653, 1)]),
  (3967, 6, [(2, 1), (3, 1), (661, 1)]),
  (4003, 2, [(2, 1), (3, 1), (23, 1), (29, 1)]),
  (4019, 2, [(2, 1), (7, 2), (41, 1)]),
  (4027, 3, [(2, 1), (3, 1), (11, 1), (61, 1)]),
  (4099, 2, [(2, 1), (3, 1), (683, 1)]),
  (4139, 2, [(2, 1), (2069, 1)]),
  (4201, 11, [(2, 3), (3, 1), (5, 2), (7, 1)]),
  (4243, 2, [(2, 1), (3, 1), (7, 1), (101, 1)]),
  (4253, 2, [(2, 2), (1063, 1)]),
  (4289, 3, [(2, 6), (67, 1)]),
  (4349, 2, [(2, 2), (1087, 1)]),
  (4373, 2, [(2, 2), (1093, 1)]),
  (4397, 2, [(2, 2), (7, 1), (157, 1)]),
  (4409, 3, [(2, 3), (19, 1), (29, 1)]),
  (4447, 3, [(2, 1), (3, 2), (13, 1), (19, 1)]),
  (4451, 2, [(2, 1), (5, 2), (89, 1)]),
  (4493, 2, [(2, 2), (1123, 1)]),
  (4507, 2, [(2, 1), (3, 1), (751, 1)]),
  (4519, 3, [(2, 1), (3, 2), (251, 1)]),
  (4523, 5, [(2, 1), (7, 1), (17, 1), (19, 1)]),
  (4567, 3, [(2, 1), (3, 1), (761, 1)]),
  (4583, 5, [(2, 1), (29, 1), (79, 1)]),
  (4733, 5, [(2, 2), (7, 1), (13, 2)]),
  (4783, 6, [(2, 1), (3, 1), (797, 1)]),
  (4787, 2, [(2, 1), (2393, 1)]),
  (4793, 3, [(2, 3), (599, 1)]),
  (4817, 3, [(2, 4), (7, 1), (43, 1)]),
  (4861, 11, [(2, 2), (3, 5), (5, 1)]),
  (4871, 11, [(2, 1), (5, 1), (487, 1)]),
  (4909, 6, [(2, 2), (3, 1), (409, 1)]),
  (4969, 11, [(2, 3), (3, 3), (23, 1)]),
  (4993, 5, [(2, 7), (3, 1), (13, 1)]),
  (5009, 3, [(2, 4), (313, 1)]),
  (5023, 3, [(2, 1), (3, 4), (31, 1)]),
  (5051, 2, [(2, 1), (5, 2), (101, 1)]),
  (5077, 2, [(2, 2), (3, 3), (47, 1)]),
  (5171, 2, [(2, 1), (5, 1), (11, 1), (47, 1)]),
  (5189, 2, [(2, 2), (1297, 1)]),
  (5209, 17, [(2, 3), (3, 1), (7, 1), (31, 1)]),
  (5233, 10, [(2, 4), (3, 1), (109, 1)]),
  (5303, 5, [(2, 1), (11, 1), (241, 1)]),
  (5323, 5, [(2, 1), (3, 1), (887, 1)]),
  (5347, 3, [(2, 1), (3, 5), (11, 1)]),
  (5387, 2, [(2, 1), (2693, 1)]),
  (5431, 3, [(2, 1), (3, 1), (5, 1), (181, 1)]),
  (5437, 5, [(2, 2), (3, 2), (151, 1)]),
  (5449, 7, [(2, 3), (3, 1), (227, 1)]),
  (5501, 2, [(2, 2), (5, 3), (11, 1)]),
  (5521, 11, [(2, 4), (3, 1), (5, 1), (23, 1)]),
  (5569, 13, [(2, 6), (3, 1), (29, 1)]),
  (5641, 14, [(2, 3), (3, 1), (5, 1), (47, 1)]),
  (5653, 5, [(2, 2), (3, 2), (157, 1)]),
  (5743, 10, [(2, 1), (3, 2), (11, 1), (29, 1)]),
  (5813, 2, [(2, 2), (1453, 1)]),
  (5839, 6, [(2, 1), (3, 1), (7, 1), (139, 1)]),
  (5849, 3, [(2, 3), (17, 1), (43, 1)]),
  (5857, 7, [(2, 5), (3, 1), (61, 1)]),
  (5867, 5, [(2, 1), (7, 1), (419, 1)]),
  (5881, 31, [(2, 3), (3, 1), (5, 1), (7, 2)]),
  (5927, 5, [(2, 1), (2963, 1)]),
  (5987, 2, [(2, 1), (41, 1), (73, 1)])
]

private def primeTable_4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (6011, 2, [(2, 1), (5, 1), (601, 1)]),
  (6037, 5, [(2, 2), (3, 1), (503, 1)]),
  (6133, 5, [(2, 2), (3, 1), (7, 1), (73, 1)]),
  (6221, 3, [(2, 2), (5, 1), (311, 1)]),
  (6229, 2, [(2, 2), (3, 2), (173, 1)]),
  (6287, 7, [(2, 1), (7, 1), (449, 1)]),
  (6343, 3, [(2, 1), (3, 1), (7, 1), (151, 1)]),
  (6361, 19, [(2, 3), (3, 1), (5, 1), (53, 1)]),
  (6373, 2, [(2, 2), (3, 3), (59, 1)]),
  (6449, 3, [(2, 4), (13, 1), (31, 1)]),
  (6521, 6, [(2, 3), (5, 1), (163, 1)]),
  (6581, 14, [(2, 2), (5, 1), (7, 1), (47, 1)]),
  (6661, 6, [(2, 2), (3, 2), (5, 1), (37, 1)]),
  (6793, 10, [(2, 3), (3, 1), (283, 1)]),
  (6907, 2, [(2, 1), (3, 1), (1151, 1)]),
  (7001, 3, [(2, 3), (5, 3), (7, 1)]),
  (7103, 5, [(2, 1), (53, 1), (67, 1)]),
  (7121, 3, [(2, 4), (5, 1), (89, 1)]),
  (7129, 7, [(2, 3), (3, 4), (11, 1)]),
  (7159, 3, [(2, 1), (3, 1), (1193, 1)]),
  (7193, 3, [(2, 3), (29, 1), (31, 1)]),
  (7211, 2, [(2, 1), (5, 1), (7, 1), (103, 1)]),
  (7229, 2, [(2, 2), (13, 1), (139, 1)]),
  (7237, 2, [(2, 2), (3, 3), (67, 1)]),
  (7451, 2, [(2, 1), (5, 2), (149, 1)]),
  (7457, 3, [(2, 5), (233, 1)]),
  (7459, 2, [(2, 1), (3, 1), (11, 1), (113, 1)]),
  (7481, 6, [(2, 3), (5, 1), (11, 1), (17, 1)]),
  (7507, 2, [(2, 1), (3, 3), (139, 1)]),
  (7573, 2, [(2, 2), (3, 1), (631, 1)]),
  (7639, 7, [(2, 1), (3, 1), (19, 1), (67, 1)]),
  (7691, 2, [(2, 1), (5, 1), (769, 1)]),
  (7699, 3, [(2, 1), (3, 1), (1283, 1)]),
  (7789, 2, [(2, 2), (3, 1), (11, 1), (59, 1)]),
  (7873, 5, [(2, 6), (3, 1), (41, 1)]),
  (8081, 3, [(2, 4), (5, 1), (101, 1)]),
  (8117, 2, [(2, 2), (2029, 1)]),
  (8179, 2, [(2, 1), (3, 1), (29, 1), (47, 1)]),
  (8219, 2, [(2, 1), (7, 1), (587, 1)]),
  (8273, 3, [(2, 4), (11, 1), (47, 1)]),
  (8467, 2, [(2, 1), (3, 1), (17, 1), (83, 1)]),
  (8669, 2, [(2, 2), (11, 1), (197, 1)]),
  (8689, 13, [(2, 4), (3, 1), (181, 1)]),
  (8699, 2, [(2, 1), (4349, 1)]),
  (8761, 23, [(2, 3), (3, 1), (5, 1), (73, 1)]),
  (8803, 2, [(2, 1), (3, 3), (163, 1)]),
  (8819, 2, [(2, 1), (4409, 1)]),
  (8839, 3, [(2, 1), (3, 2), (491, 1)]),
  (8951, 13, [(2, 1), (5, 2), (179, 1)]),
  (9151, 3, [(2, 1), (3, 1), (5, 2), (61, 1)]),
  (9161, 3, [(2, 3), (5, 1), (229, 1)]),
  (9181, 2, [(2, 2), (3, 3), (5, 1), (17, 1)]),
  (9239, 19, [(2, 1), (31, 1), (149, 1)]),
  (9293, 2, [(2, 2), (23, 1), (101, 1)]),
  (9337, 5, [(2, 3), (3, 1), (389, 1)]),
  (9341, 2, [(2, 2), (5, 1), (467, 1)]),
  (9433, 5, [(2, 3), (3, 2), (131, 1)]),
  (9539, 2, [(2, 1), (19, 1), (251, 1)]),
  (9587, 2, [(2, 1), (4793, 1)]),
  (9629, 2, [(2, 2), (29, 1), (83, 1)]),
  (9781, 6, [(2, 2), (3, 1), (5, 1), (163, 1)]),
  (9791, 11, [(2, 1), (5, 1), (11, 1), (89, 1)]),
  (9803, 2, [(2, 1), (13, 2), (29, 1)]),
  (10037, 2, [(2, 2), (13, 1), (193, 1)]),
  (10091, 2, [(2, 1), (5, 1), (1009, 1)]),
  (10103, 5, [(2, 1), (5051, 1)]),
  (10169, 3, [(2, 3), (31, 1), (41, 1)]),
  (10177, 7, [(2, 6), (3, 1), (53, 1)]),
  (10313, 3, [(2, 3), (1289, 1)]),
  (10343, 5, [(2, 1), (5171, 1)]),
  (10531, 3, [(2, 1), (3, 4), (5, 1), (13, 1)]),
  (10613, 2, [(2, 2), (7, 1), (379, 1)]),
  (10771, 3, [(2, 1), (3, 1), (5, 1), (359, 1)]),
  (10853, 2, [(2, 2), (2713, 1)]),
  (11003, 2, [(2, 1), (5501, 1)]),
  (11131, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]),
  (11173, 5, [(2, 2), (3, 1), (7, 2), (19, 1)]),
  (11197, 2, [(2, 2), (3, 2), (311, 1)]),
  (11261, 2, [(2, 2), (5, 1), (563, 1)]),
  (11317, 2, [(2, 2), (3, 1), (23, 1), (41, 1)]),
  (11491, 3, [(2, 1), (3, 1), (5, 1), (383, 1)]),
  (11503, 3, [(2, 1), (3, 4), (71, 1)]),
  (11519, 7, [(2, 1), (13, 1), (443, 1)]),
  (11719, 6, [(2, 1), (3, 3), (7, 1), (31, 1)]),
  (11743, 3, [(2, 1), (3, 1), (19, 1), (103, 1)]),
  (11887, 3, [(2, 1), (3, 1), (7, 1), (283, 1)]),
  (11909, 2, [(2, 2), (13, 1), (229, 1)]),
  (11923, 5, [(2, 1), (3, 1), (1987, 1)]),
  (11971, 10, [(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]),
  (12011, 2, [(2, 1), (5, 1), (1201, 1)]),
  (12037, 5, [(2, 2), (3, 1), (17, 1), (59, 1)]),
  (12289, 11, [(2, 12), (3, 1)]),
  (12373, 2, [(2, 2), (3, 1), (1031, 1)]),
  (12433, 13, [(2, 4), (3, 1), (7, 1), (37, 1)]),
  (12457, 10, [(2, 3), (3, 2), (173, 1)]),
  (12479, 23, [(2, 1), (17, 1), (367, 1)]),
  (12491, 2, [(2, 1), (5, 1), (1249, 1)]),
  (12553, 5, [(2, 3), (3, 1), (523, 1)]),
  (12577, 10, [(2, 5), (3, 1), (131, 1)]),
  (12601, 11, [(2, 3), (3, 2), (5, 2), (7, 1)])
]

private def primeTable_5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (12821, 2, [(2, 2), (5, 1), (641, 1)]),
  (12823, 3, [(2, 1), (3, 1), (2137, 1)]),
  (12893, 3, [(2, 2), (11, 1), (293, 1)]),
  (12899, 2, [(2, 1), (6449, 1)]),
  (12941, 2, [(2, 2), (5, 1), (647, 1)]),
  (13043, 2, [(2, 1), (6521, 1)]),
  (13183, 3, [(2, 1), (3, 1), (13, 3)]),
  (13331, 2, [(2, 1), (5, 1), (31, 1), (43, 1)]),
  (13597, 5, [(2, 2), (3, 1), (11, 1), (103, 1)]),
  (13877, 2, [(2, 2), (3469, 1)]),
  (13903, 3, [(2, 1), (3, 1), (7, 1), (331, 1)]),
  (13999, 3, [(2, 1), (3, 1), (2333, 1)]),
  (14081, 3, [(2, 8), (5, 1), (11, 1)]),
  (14107, 2, [(2, 1), (3, 1), (2351, 1)]),
  (14143, 3, [(2, 1), (3, 1), (2357, 1)]),
  (14327, 5, [(2, 1), (13, 1), (19, 1), (29, 1)]),
  (14423, 5, [(2, 1), (7211, 1)]),
  (14657, 3, [(2, 6), (229, 1)]),
  (14759, 17, [(2, 1), (47, 1), (157, 1)]),
  (14813, 2, [(2, 2), (7, 1), (23, 2)]),
  (15193, 5, [(2, 3), (3, 2), (211, 1)]),
  (15271, 11, [(2, 1), (3, 1), (5, 1), (509, 1)]),
  (15319, 3, [(2, 1), (3, 2), (23, 1), (37, 1)]),
  (15649, 11, [(2, 5), (3, 1), (163, 1)]),
  (15889, 21, [(2, 4), (3, 1), (331, 1)]),
  (15901, 10, [(2, 2), (3, 1), (5, 2), (53, 1)]),
  (15991, 12, [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]),
  (16067, 2, [(2, 1), (29, 1), (277, 1)]),
  (16249, 17, [(2, 3), (3, 1), (677, 1)]),
  (16381, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)]),
  (16427, 2, [(2, 1), (43, 1), (191, 1)]),
  (16433, 3, [(2, 4), (13, 1), (79, 1)]),
  (16493, 2, [(2, 2), (7, 1), (19, 1), (31, 1)]),
  (16547, 2, [(2, 1), (8273, 1)]),
  (16561, 7, [(2, 4), (3, 2), (5, 1), (23, 1)]),
  (16759, 3, [(2, 1), (3, 2), (7, 2), (19, 1)]),
  (16811, 7, [(2, 1), (5, 1), (41, 2)]),
  (16987, 3, [(2, 1), (3, 1), (19, 1), (149, 1)]),
  (17099, 2, [(2, 1), (83, 1), (103, 1)]),
  (17599, 6, [(2, 1), (3, 1), (7, 1), (419, 1)]),
  (17707, 3, [(2, 1), (3, 1), (13, 1), (227, 1)]),
  (17729, 3, [(2, 6), (277, 1)]),
  (18229, 2, [(2, 2), (3, 1), (7, 2), (31, 1)]),
  (18307, 11, [(2, 1), (3, 4), (113, 1)]),
  (18341, 3, [(2, 2), (5, 1), (7, 1), (131, 1)]),
  (18397, 6, [(2, 2), (3, 2), (7, 1), (73, 1)]),
  (18713, 3, [(2, 3), (2339, 1)]),
  (19081, 17, [(2, 3), (3, 2), (5, 1), (53, 1)]),
  (19121, 6, [(2, 4), (5, 1), (239, 1)]),
  (19417, 5, [(2, 3), (3, 1), (809, 1)]),
  (19427, 2, [(2, 1), (11, 1), (883, 1)]),
  (19433, 3, [(2, 3), (7, 1), (347, 1)]),
  (19463, 5, [(2, 1), (37, 1), (263, 1)]),
  (19469, 2, [(2, 2), (31, 1), (157, 1)]),
  (19727, 5, [(2, 1), (7, 1), (1409, 1)]),
  (19759, 3, [(2, 1), (3, 1), (37, 1), (89, 1)]),
  (19861, 11, [(2, 2), (3, 1), (5, 1), (331, 1)]),
  (20129, 3, [(2, 5), (17, 1), (37, 1)]),
  (20219, 2, [(2, 1), (11, 1), (919, 1)]),
  (20323, 2, [(2, 1), (3, 2), (1129, 1)]),
  (20347, 3, [(2, 1), (3, 1), (3391, 1)]),
  (20393, 3, [(2, 3), (2549, 1)]),
  (20407, 5, [(2, 1), (3, 1), (19, 1), (179, 1)]),
  (20611, 2, [(2, 1), (3, 2), (5, 1), (229, 1)]),
  (20809, 7, [(2, 3), (3, 2), (17, 2)]),
  (21149, 3, [(2, 2), (17, 1), (311, 1)]),
  (21191, 7, [(2, 1), (5, 1), (13, 1), (163, 1)]),
  (21227, 2, [(2, 1), (10613, 1)]),
  (21247, 3, [(2, 1), (3, 1), (3541, 1)]),
  (21529, 11, [(2, 3), (3, 2), (13, 1), (23, 1)]),
  (21649, 14, [(2, 4), (3, 1), (11, 1), (41, 1)]),
  (21713, 3, [(2, 4), (23, 1), (59, 1)]),
  (21911, 13, [(2, 1), (5, 1), (7, 1), (313, 1)]),
  (22133, 2, [(2, 2), (11, 1), (503, 1)]),
  (22159, 6, [(2, 1), (3, 2), (1231, 1)]),
  (22277, 2, [(2, 2), (5569, 1)]),
  (22307, 2, [(2, 1), (19, 1), (587, 1)]),
  (22769, 3, [(2, 4), (1423, 1)]),
  (22861, 2, [(2, 2), (3, 2), (5, 1), (127, 1)]),
  (22907, 5, [(2, 1), (13, 1), (881, 1)]),
  (23029, 2, [(2, 2), (3, 1), (19, 1), (101, 1)]),
  (23081, 3, [(2, 3), (5, 1), (577, 1)]),
  (24413, 2, [(2, 2), (17, 1), (359, 1)]),
  (24473, 3, [(2, 3), (7, 1), (19, 1), (23, 1)]),
  (24509, 2, [(2, 2), (11, 1), (557, 1)]),
  (25247, 5, [(2, 1), (13, 1), (971, 1)]),
  (25391, 7, [(2, 1), (5, 1), (2539, 1)]),
  (25409, 3, [(2, 6), (397, 1)]),
  (25799, 7, [(2, 1), (12899, 1)]),
  (25849, 7, [(2, 3), (3, 2), (359, 1)]),
  (25913, 3, [(2, 3), (41, 1), (79, 1)]),
  (26293, 6, [(2, 2), (3, 1), (7, 1), (313, 1)]),
  (26297, 3, [(2, 3), (19, 1), (173, 1)]),
  (26557, 2, [(2, 2), (3, 1), (2213, 1)]),
  (26683, 2, [(2, 1), (3, 1), (4447, 1)]),
  (26759, 13, [(2, 1), (17, 1), (787, 1)]),
  (27073, 5, [(2, 6), (3, 2), (47, 1)]),
  (27409, 13, [(2, 4), (3, 1), (571, 1)]),
  (27901, 2, [(2, 2), (3, 2), (5, 2), (31, 1)]),
  (28051, 2, [(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)])
]

private def primeTable_6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (28099, 2, [(2, 1), (3, 2), (7, 1), (223, 1)]),
  (28163, 2, [(2, 1), (14081, 1)]),
  (28351, 6, [(2, 1), (3, 4), (5, 2), (7, 1)]),
  (28409, 3, [(2, 3), (53, 1), (67, 1)]),
  (28901, 3, [(2, 2), (5, 2), (17, 2)]),
  (29251, 2, [(2, 1), (3, 2), (5, 3), (13, 1)]),
  (29741, 2, [(2, 2), (5, 1), (1487, 1)]),
  (29927, 5, [(2, 1), (13, 1), (1151, 1)]),
  (30097, 10, [(2, 4), (3, 2), (11, 1), (19, 1)]),
  (30271, 3, [(2, 1), (3, 1), (5, 1), (1009, 1)]),
  (30319, 3, [(2, 1), (3, 1), (31, 1), (163, 1)]),
  (30389, 2, [(2, 2), (71, 1), (107, 1)]),
  (31223, 5, [(2, 1), (67, 1), (233, 1)]),
  (31391, 31, [(2, 1), (5, 1), (43, 1), (73, 1)]),
  (31481, 6, [(2, 3), (5, 1), (787, 1)]),
  (32413, 5, [(2, 2), (3, 1), (37, 1), (73, 1)]),
  (32717, 2, [(2, 2), (8179, 1)]),
  (32987, 2, [(2, 1), (16493, 1)]),
  (33023, 5, [(2, 1), (11, 1), (19, 1), (79, 1)]),
  (33037, 2, [(2, 2), (3, 1), (2753, 1)]),
  (33349, 2, [(2, 2), (3, 1), (7, 1), (397, 1)]),
  (33457, 10, [(2, 4), (3, 1), (17, 1), (41, 1)]),
  (33469, 2, [(2, 2), (3, 1), (2789, 1)]),
  (33679, 3, [(2, 1), (3, 2), (1871, 1)]),
  (34313, 3, [(2, 3), (4289, 1)]),
  (34351, 3, [(2, 1), (3, 1), (5, 2), (229, 1)]),
  (34913, 3, [(2, 5), (1091, 1)]),
  (35533, 2, [(2, 2), (3, 3), (7, 1), (47, 1)]),
  (35747, 2, [(2, 1), (61, 1), (293, 1)]),
  (36683, 2, [(2, 1), (18341, 1)]),
  (36847, 3, [(2, 1), (3, 2), (23, 1), (89, 1)]),
  (36973, 2, [(2, 2), (3, 2), (13, 1), (79, 1)]),
  (37361, 3, [(2, 4), (5, 1), (467, 1)]),
  (37591, 6, [(2, 1), (3, 1), (5, 1), (7, 1), (179, 1)]),
  (38239, 13, [(2, 1), (3, 1), (6373, 1)]),
  (38351, 11, [(2, 1), (5, 2), (13, 1), (59, 1)]),
  (38459, 2, [(2, 1), (7, 1), (41, 1), (67, 1)]),
  (39191, 11, [(2, 1), (5, 1), (3919, 1)]),
  (40693, 2, [(2, 2), (3, 1), (3391, 1)]),
  (40751, 14, [(2, 1), (5, 3), (163, 1)]),
  (40787, 2, [(2, 1), (20393, 1)]),
  (40867, 2, [(2, 1), (3, 1), (7, 2), (139, 1)]),
  (41231, 7, [(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]),
  (41269, 2, [(2, 2), (3, 1), (19, 1), (181, 1)]),
  (42073, 5, [(2, 3), (3, 1), (1753, 1)]),
  (42967, 3, [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]),
  (43067, 2, [(2, 1), (61, 1), (353, 1)]),
  (43441, 11, [(2, 4), (3, 1), (5, 1), (181, 1)]),
  (44741, 2, [(2, 2), (5, 1), (2237, 1)]),
  (45137, 3, [(2, 4), (7, 1), (13, 1), (31, 1)]),
  (45329, 3, [(2, 4), (2833, 1)]),
  (45403, 3, [(2, 1), (3, 1), (7, 1), (23, 1), (47, 1)]),
  (46027, 2, [(2, 1), (3, 2), (2557, 1)]),
  (46147, 2, [(2, 1), (3, 1), (7691, 1)]),
  (46181, 2, [(2, 2), (5, 1), (2309, 1)]),
  (46399, 3, [(2, 1), (3, 1), (11, 1), (19, 1), (37, 1)]),
  (46807, 3, [(2, 1), (3, 1), (29, 1), (269, 1)]),
  (47533, 2, [(2, 2), (3, 1), (17, 1), (233, 1)]),
  (47741, 3, [(2, 2), (5, 1), (7, 1), (11, 1), (31, 1)]),
  (48491, 2, [(2, 1), (5, 1), (13, 1), (373, 1)]),
  (48677, 2, [(2, 2), (43, 1), (283, 1)]),
  (48857, 3, [(2, 3), (31, 1), (197, 1)]),
  (49019, 2, [(2, 1), (24509, 1)]),
  (49171, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (149, 1)]),
  (49919, 7, [(2, 1), (11, 1), (2269, 1)]),
  (50123, 2, [(2, 1), (19, 1), (1319, 1)]),
  (51599, 7, [(2, 1), (25799, 1)]),
  (51691, 10, [(2, 1), (3, 1), (5, 1), (1723, 1)]),
  (51797, 3, [(2, 2), (23, 1), (563, 1)]),
  (51827, 2, [(2, 1), (25913, 1)]),
  (52369, 13, [(2, 4), (3, 1), (1091, 1)]),
  (52721, 3, [(2, 4), (5, 1), (659, 1)]),
  (52733, 2, [(2, 2), (13183, 1)]),
  (53831, 7, [(2, 1), (5, 1), (7, 1), (769, 1)]),
  (53849, 3, [(2, 3), (53, 1), (127, 1)]),
  (54083, 2, [(2, 1), (7, 1), (3863, 1)]),
  (54101, 3, [(2, 2), (5, 2), (541, 1)]),
  (54163, 2, [(2, 1), (3, 3), (17, 1), (59, 1)]),
  (54311, 11, [(2, 1), (5, 1), (5431, 1)]),
  (54907, 2, [(2, 1), (3, 1), (9151, 1)]),
  (55001, 3, [(2, 3), (5, 4), (11, 1)]),
  (55667, 2, [(2, 1), (13, 1), (2141, 1)]),
  (56009, 3, [(2, 3), (7001, 1)]),
  (56599, 3, [(2, 1), (3, 1), (9433, 1)]),
  (57803, 2, [(2, 1), (28901, 1)]),
  (58207, 5, [(2, 1), (3, 1), (89, 1), (109, 1)]),
  (58579, 2, [(2, 1), (3, 1), (13, 1), (751, 1)]),
  (58909, 2, [(2, 2), (3, 1), (4909, 1)]),
  (59239, 3, [(2, 1), (3, 3), (1097, 1)]),
  (59921, 3, [(2, 4), (5, 1), (7, 1), (107, 1)]),
  (60383, 5, [(2, 1), (7, 1), (19, 1), (227, 1)]),
  (61717, 2, [(2, 2), (3, 1), (37, 1), (139, 1)]),
  (62131, 2, [(2, 1), (3, 1), (5, 1), (19, 1), (109, 1)]),
  (62903, 5, [(2, 1), (7, 1), (4493, 1)]),
  (63197, 2, [(2, 2), (7, 1), (37, 1), (61, 1)]),
  (63697, 5, [(2, 4), (3, 1), (1327, 1)]),
  (64033, 5, [(2, 5), (3, 1), (23, 1), (29, 1)]),
  (64627, 5, [(2, 1), (3, 1), (10771, 1)]),
  (64937, 3, [(2, 3), (8117, 1)]),
  (65053, 5, [(2, 2), (3, 2), (13, 1), (139, 1)])
]

private def primeTable_7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (66047, 5, [(2, 1), (33023, 1)]),
  (67567, 3, [(2, 1), (3, 1), (11261, 1)]),
  (67931, 6, [(2, 1), (5, 1), (6793, 1)]),
  (69019, 2, [(2, 1), (3, 1), (11503, 1)]),
  (69827, 2, [(2, 1), (34913, 1)]),
  (72047, 5, [(2, 1), (13, 1), (17, 1), (163, 1)]),
  (72313, 5, [(2, 3), (3, 1), (23, 1), (131, 1)]),
  (72923, 2, [(2, 1), (19, 2), (101, 1)]),
  (73471, 3, [(2, 1), (3, 1), (5, 1), (31, 1), (79, 1)]),
  (73561, 13, [(2, 3), (3, 1), (5, 1), (613, 1)]),
  (73637, 2, [(2, 2), (41, 1), (449, 1)]),
  (73679, 14, [(2, 1), (11, 1), (17, 1), (197, 1)]),
  (75533, 2, [(2, 2), (23, 1), (821, 1)]),
  (77261, 2, [(2, 2), (5, 1), (3863, 1)]),
  (78919, 3, [(2, 1), (3, 1), (7, 1), (1879, 1)]),
  (81233, 3, [(2, 4), (5077, 1)]),
  (82463, 5, [(2, 1), (41231, 1)]),
  (83579, 2, [(2, 1), (11, 1), (29, 1), (131, 1)]),
  (85909, 2, [(2, 2), (3, 1), (7159, 1)]),
  (86993, 3, [(2, 4), (5437, 1)]),
  (87589, 2, [(2, 2), (3, 3), (811, 1)]),
  (88817, 3, [(2, 4), (7, 1), (13, 1), (61, 1)]),
  (91159, 6, [(2, 1), (3, 1), (15193, 1)]),
  (92243, 2, [(2, 1), (17, 1), (2713, 1)]),
  (92363, 2, [(2, 1), (46181, 1)]),
  (95083, 2, [(2, 1), (3, 1), (13, 1), (23, 1), (53, 1)]),
  (95483, 2, [(2, 1), (47741, 1)]),
  (97579, 2, [(2, 1), (3, 3), (13, 1), (139, 1)]),
  (100699, 2, [(2, 1), (3, 1), (13, 1), (1291, 1)]),
  (100937, 3, [(2, 3), (11, 1), (31, 1), (37, 1)]),
  (101323, 2, [(2, 1), (3, 2), (13, 1), (433, 1)]),
  (101771, 2, [(2, 1), (5, 1), (10177, 1)]),
  (103567, 7, [(2, 1), (3, 1), (41, 1), (421, 1)]),
  (106243, 3, [(2, 1), (3, 1), (17707, 1)]),
  (107699, 2, [(2, 1), (53849, 1)]),
  (108293, 2, [(2, 2), (27073, 1)]),
  (108347, 2, [(2, 1), (7, 1), (71, 1), (109, 1)]),
  (109049, 3, [(2, 3), (43, 1), (317, 1)]),
  (110251, 7, [(2, 1), (3, 2), (5, 3), (7, 2)]),
  (110323, 3, [(2, 1), (3, 5), (227, 1)]),
  (116731, 3, [(2, 1), (3, 2), (5, 1), (1297, 1)]),
  (116981, 2, [(2, 2), (5, 1), (5849, 1)]),
  (121787, 2, [(2, 1), (7, 1), (8699, 1)]),
  (123667, 2, [(2, 1), (3, 1), (20611, 1)]),
  (123757, 2, [(2, 2), (3, 1), (10313, 1)]),
  (129403, 2, [(2, 1), (3, 2), (7, 1), (13, 1), (79, 1)]),
  (129749, 2, [(2, 2), (163, 1), (199, 1)]),
  (130399, 3, [(2, 1), (3, 1), (103, 1), (211, 1)]),
  (134077, 2, [(2, 2), (3, 1), (11173, 1)]),
  (135617, 3, [(2, 6), (13, 1), (163, 1)]),
  (139303, 6, [(2, 1), (3, 2), (71, 1), (109, 1)]),
  (142189, 2, [(2, 2), (3, 1), (17, 2), (41, 1)]),
  (144341, 2, [(2, 2), (5, 1), (7, 1), (1031, 1)]),
  (147253, 2, [(2, 2), (3, 1), (7, 1), (1753, 1)]),
  (148123, 2, [(2, 1), (3, 3), (13, 1), (211, 1)]),
  (149749, 2, [(2, 2), (3, 1), (12479, 1)]),
  (150089, 3, [(2, 3), (73, 1), (257, 1)]),
  (151687, 3, [(2, 1), (3, 3), (53, 2)]),
  (151817, 5, [(2, 3), (7, 1), (2711, 1)]),
  (154523, 2, [(2, 1), (77261, 1)]),
  (155809, 14, [(2, 5), (3, 2), (541, 1)]),
  (159667, 2, [(2, 1), (3, 1), (13, 1), (23, 1), (89, 1)]),
  (161753, 3, [(2, 3), (20219, 1)]),
  (163811, 6, [(2, 1), (5, 1), (16381, 1)]),
  (167117, 2, [(2, 2), (41, 1), (1019, 1)]),
  (171869, 2, [(2, 2), (42967, 1)]),
  (173923, 2, [(2, 1), (3, 1), (7, 1), (41, 1), (101, 1)]),
  (175229, 2, [(2, 2), (71, 1), (617, 1)]),
  (180137, 3, [(2, 3), (11, 1), (23, 1), (89, 1)]),
  (180161, 3, [(2, 6), (5, 1), (563, 1)]),
  (190579, 2, [(2, 1), (3, 1), (23, 1), (1381, 1)]),
  (190811, 2, [(2, 1), (5, 1), (19081, 1)]),
  (198733, 2, [(2, 2), (3, 1), (16561, 1)]),
  (203279, 13, [(2, 1), (37, 1), (41, 1), (67, 1)]),
  (207197, 2, [(2, 2), (11, 1), (17, 1), (277, 1)]),
  (207343, 3, [(2, 1), (3, 2), (11519, 1)]),
  (209563, 26, [(2, 1), (3, 1), (53, 1), (659, 1)]),
  (210739, 11, [(2, 1), (3, 1), (11, 1), (31, 1), (103, 1)]),
  (213203, 2, [(2, 1), (11, 2), (881, 1)]),
  (213209, 3, [(2, 3), (29, 1), (919, 1)]),
  (215399, 7, [(2, 1), (107699, 1)]),
  (226337, 3, [(2, 5), (11, 1), (643, 1)]),
  (227533, 2, [(2, 2), (3, 1), (67, 1), (283, 1)]),
  (229549, 6, [(2, 2), (3, 1), (11, 1), (37, 1), (47, 1)]),
  (235699, 2, [(2, 1), (3, 1), (163, 1), (241, 1)]),
  (251983, 3, [(2, 1), (3, 2), (13999, 1)]),
  (254857, 10, [(2, 3), (3, 1), (7, 1), (37, 1), (41, 1)]),
  (255709, 6, [(2, 2), (3, 2), (7103, 1)]),
  (258283, 2, [(2, 1), (3, 3), (4783, 1)]),
  (259459, 7, [(2, 1), (3, 1), (83, 1), (521, 1)]),
  (259643, 2, [(2, 1), (131, 1), (991, 1)]),
  (260213, 2, [(2, 2), (65053, 1)]),
  (270269, 2, [(2, 2), (67567, 1)]),
  (274333, 2, [(2, 2), (3, 1), (22861, 1)]),
  (276883, 2, [(2, 1), (3, 1), (46147, 1)]),
  (277097, 3, [(2, 3), (19, 1), (1823, 1)]),
  (278701, 21, [(2, 2), (3, 1), (5, 2), (929, 1)]),
  (285977, 3, [(2, 3), (35747, 1)]),
  (288307, 2, [(2, 1), (3, 3), (19, 1), (281, 1)]),
  (289369, 7, [(2, 3), (3, 2), (4019, 1)])
]

private def primeTable_8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (296921, 6, [(2, 3), (5, 1), (13, 1), (571, 1)]),
  (297019, 2, [(2, 1), (3, 2), (29, 1), (569, 1)]),
  (305219, 2, [(2, 1), (17, 1), (47, 1), (191, 1)]),
  (306953, 3, [(2, 3), (17, 1), (37, 1), (61, 1)]),
  (310283, 6, [(2, 1), (7, 1), (37, 1), (599, 1)]),
  (315527, 5, [(2, 1), (79, 1), (1997, 1)]),
  (324979, 2, [(2, 1), (3, 1), (54163, 1)]),
  (336613, 2, [(2, 2), (3, 1), (28051, 1)]),
  (337097, 3, [(2, 3), (29, 1), (1453, 1)]),
  (339091, 10, [(2, 1), (3, 1), (5, 1), (89, 1), (127, 1)]),
  (341827, 2, [(2, 1), (3, 1), (23, 1), (2477, 1)]),
  (342143, 5, [(2, 1), (17, 1), (29, 1), (347, 1)]),
  (349507, 2, [(2, 1), (3, 2), (19417, 1)]),
  (350459, 2, [(2, 1), (175229, 1)]),
  (353459, 6, [(2, 1), (7, 1), (25247, 1)]),
  (356893, 2, [(2, 2), (3, 1), (29741, 1)]),
  (365903, 5, [(2, 1), (19, 1), (9629, 1)]),
  (381439, 6, [(2, 1), (3, 2), (21191, 1)]),
  (391847, 7, [(2, 1), (7, 1), (13, 1), (2153, 1)]),
  (399353, 3, [(2, 3), (49919, 1)]),
  (400199, 7, [(2, 1), (401, 1), (499, 1)]),
  (406559, 19, [(2, 1), (203279, 1)]),
  (408959, 11, [(2, 1), (11, 1), (29, 1), (641, 1)]),
  (426407, 5, [(2, 1), (213203, 1)]),
  (430649, 3, [(2, 3), (53831, 1)]),
  (430799, 13, [(2, 1), (215399, 1)]),
  (434699, 2, [(2, 1), (11, 1), (19759, 1)]),
  (437959, 3, [(2, 1), (3, 2), (29, 1), (839, 1)]),
  (448199, 11, [(2, 1), (31, 1), (7229, 1)]),
  (451103, 5, [(2, 1), (283, 1), (797, 1)]),
  (475523, 2, [(2, 1), (73, 1), (3257, 1)]),
  (476279, 11, [(2, 1), (11, 1), (21649, 1)]),
  (477359, 7, [(2, 1), (7, 2), (4871, 1)]),
  (480383, 5, [(2, 1), (7, 1), (34313, 1)]),
  (484439, 7, [(2, 1), (43, 2), (131, 1)]),
  (486539, 2, [(2, 1), (13, 1), (18713, 1)]),
  (512903, 5, [(2, 1), (13, 1), (19727, 1)]),
  (519287, 5, [(2, 1), (259643, 1)]),
  (536609, 3, [(2, 5), (41, 1), (409, 1)]),
  (540539, 2, [(2, 1), (270269, 1)]),
  (545231, 7, [(2, 1), (5, 1), (7, 1), (7789, 1)]),
  (564401, 6, [(2, 4), (5, 2), (17, 1), (83, 1)]),
  (584777, 3, [(2, 3), (67, 1), (1091, 1)]),
  (585791, 13, [(2, 1), (5, 1), (58579, 1)]),
  (602999, 11, [(2, 1), (11, 1), (27409, 1)]),
  (610439, 7, [(2, 1), (305219, 1)]),
  (616223, 5, [(2, 1), (61, 1), (5051, 1)]),
  (620567, 5, [(2, 1), (310283, 1)]),
  (630863, 5, [(2, 1), (61, 1), (5171, 1)]),
  (633599, 7, [(2, 1), (7, 1), (167, 1), (271, 1)]),
  (637459, 2, [(2, 1), (3, 1), (106243, 1)]),
  (643439, 11, [(2, 1), (433, 1), (743, 1)]),
  (646271, 13, [(2, 1), (5, 1), (64627, 1)]),
  (665279, 23, [(2, 1), (17, 2), (1151, 1)]),
  (681407, 5, [(2, 1), (11, 1), (47, 1), (659, 1)]),
  (684287, 5, [(2, 1), (342143, 1)]),
  (702239, 13, [(2, 1), (311, 1), (1129, 1)]),
  (706919, 11, [(2, 1), (353459, 1)]),
  (731807, 5, [(2, 1), (365903, 1)]),
  (732239, 14, [(2, 1), (13, 1), (28163, 1)]),
  (738263, 5, [(2, 1), (7, 1), (52733, 1)]),
  (738989, 2, [(2, 2), (239, 1), (773, 1)]),
  (800399, 13, [(2, 1), (400199, 1)]),
  (804383, 5, [(2, 1), (89, 1), (4519, 1)]),
  (809087, 5, [(2, 1), (397, 1), (1019, 1)]),
  (811799, 7, [(2, 1), (13, 1), (31223, 1)]),
  (861299, 2, [(2, 1), (430649, 1)]),
  (861599, 7, [(2, 1), (430799, 1)]),
  (869399, 11, [(2, 1), (434699, 1)]),
  (870911, 13, [(2, 1), (5, 1), (17, 1), (47, 1), (109, 1)]),
  (874103, 5, [(2, 1), (73, 1), (5987, 1)]),
  (875519, 7, [(2, 1), (7, 1), (23, 1), (2719, 1)]),
  (895247, 5, [(2, 1), (11, 1), (40693, 1)]),
  (909089, 3, [(2, 5), (28409, 1)]),
  (909119, 7, [(2, 1), (7, 1), (64937, 1)]),
  (915839, 11, [(2, 1), (7, 1), (11, 1), (19, 1), (313, 1)]),
  (924659, 2, [(2, 1), (7, 1), (66047, 1)]),
  (928799, 7, [(2, 1), (13, 1), (139, 1), (257, 1)]),
  (948671, 11, [(2, 1), (5, 1), (19, 1), (4993, 1)]),
  (951047, 5, [(2, 1), (475523, 1)]),
  (952559, 11, [(2, 1), (476279, 1)]),
  (954623, 5, [(2, 1), (29, 1), (109, 1), (151, 1)]),
  (954719, 19, [(2, 1), (477359, 1)]),
  (958007, 5, [(2, 1), (7, 1), (41, 1), (1669, 1)]),
  (968879, 7, [(2, 1), (484439, 1)]),
  (982871, 7, [(2, 1), (5, 1), (7, 1), (19, 1), (739, 1)]),
  (987713, 3, [(2, 6), (11, 1), (23, 1), (61, 1)]),
  (995903, 5, [(2, 1), (577, 1), (863, 1)]),
  (1006991, 13, [(2, 1), (5, 1), (100699, 1)]),
  (1025807, 5, [(2, 1), (512903, 1)]),
  (1030919, 7, [(2, 1), (7, 1), (73637, 1)]),
  (1034879, 19, [(2, 1), (13, 1), (53, 1), (751, 1)]),
  (1035959, 7, [(2, 1), (7, 2), (11, 1), (31, 2)]),
  (1043543, 5, [(2, 1), (313, 1), (1667, 1)]),
  (1051007, 5, [(2, 1), (11, 2), (43, 1), (101, 1)]),
  (1051079, 7, [(2, 1), (7, 1), (193, 1), (389, 1)]),
  (1069199, 29, [(2, 1), (13, 1), (17, 1), (41, 1), (59, 1)]),
  (1078919, 7, [(2, 1), (139, 1), (3881, 1)]),
  (1081079, 19, [(2, 1), (540539, 1)]),
  (1095551, 13, [(2, 1), (5, 2), (21911, 1)])
]

private def primeTable_9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1137203, 2, [(2, 1), (11, 1), (51691, 1)]),
  (1137263, 5, [(2, 1), (7, 1), (81233, 1)]),
  (1143071, 13, [(2, 1), (5, 1), (151, 1), (757, 1)]),
  (1154159, 13, [(2, 1), (59, 1), (9781, 1)]),
  (1163759, 7, [(2, 1), (61, 1), (9539, 1)]),
  (1170119, 11, [(2, 1), (401, 1), (1459, 1)]),
  (1191719, 7, [(2, 1), (11, 1), (19, 1), (2851, 1)]),
  (1205999, 7, [(2, 1), (602999, 1)]),
  (1221503, 5, [(2, 1), (149, 1), (4099, 1)]),
  (1224479, 7, [(2, 1), (37, 1), (16547, 1)]),
  (1236383, 5, [(2, 1), (7, 1), (47, 1), (1879, 1)]),
  (1243439, 7, [(2, 1), (7, 1), (88817, 1)]),
  (1252799, 7, [(2, 1), (17, 1), (36847, 1)]),
  (1294031, 7, [(2, 1), (5, 1), (129403, 1)]),
  (1300127, 5, [(2, 1), (17, 1), (38239, 1)]),
  (1302911, 11, [(2, 1), (5, 1), (7, 2), (2659, 1)]),
  (1309123, 3, [(2, 1), (3, 4), (8081, 1)]),
  (1311239, 13, [(2, 1), (31, 1), (21149, 1)]),
  (1335683, 2, [(2, 1), (29, 1), (23029, 1)]),
  (1343327, 5, [(2, 1), (103, 1), (6521, 1)]),
  (1399679, 13, [(2, 1), (7, 1), (17, 1), (5881, 1)]),
  (1406159, 19, [(2, 1), (13, 1), (54083, 1)]),
  (1447343, 7, [(2, 1), (13, 1), (55667, 1)]),
  (1477979, 2, [(2, 1), (738989, 1)]),
  (1482671, 7, [(2, 1), (5, 1), (7, 1), (59, 1), (359, 1)]),
  (1490999, 11, [(2, 1), (23, 1), (32413, 1)]),
  (1498223, 5, [(2, 1), (11, 2), (41, 1), (151, 1)]),
  (1498319, 7, [(2, 1), (181, 1), (4139, 1)]),
  (1516871, 11, [(2, 1), (5, 1), (151687, 1)]),
  (1526687, 5, [(2, 1), (7, 1), (109049, 1)]),
  (1545473, 3, [(2, 8), (6037, 1)]),
  (1556759, 7, [(2, 1), (7, 1), (17, 1), (31, 1), (211, 1)]),
  (1561279, 3, [(2, 1), (3, 1), (260213, 1)]),
  (1577759, 7, [(2, 1), (7, 1), (13, 1), (8669, 1)]),
  (1588859, 2, [(2, 1), (631, 1), (1259, 1)]),
  (1609079, 17, [(2, 1), (571, 1), (1409, 1)]),
  (1640879, 7, [(2, 1), (19, 1), (29, 1), (1489, 1)]),
  (1643123, 2, [(2, 1), (13, 1), (63197, 1)]),
  (1705679, 19, [(2, 1), (13, 1), (17, 2), (227, 1)]),
  (1722599, 7, [(2, 1), (861299, 1)]),
  (1789343, 5, [(2, 1), (71, 1), (12601, 1)]),
  (1792319, 7, [(2, 1), (11, 1), (257, 1), (317, 1)]),
  (1829519, 19, [(2, 1), (139, 1), (6581, 1)]),
  (1831679, 11, [(2, 1), (915839, 1)]),
  (1838591, 17, [(2, 1), (5, 1), (13, 1), (14143, 1)]),
  (1849319, 19, [(2, 1), (924659, 1)]),
  (1852559, 7, [(2, 1), (17, 1), (23, 2), (103, 1)]),
  (1867319, 17, [(2, 1), (43, 1), (21713, 1)]),
  (1876223, 5, [(2, 1), (17, 1), (139, 1), (397, 1)]),
  (1897199, 13, [(2, 1), (499, 1), (1901, 1)]),
  (1899647, 5, [(2, 1), (7, 1), (47, 1), (2887, 1)]),
  (1905791, 17, [(2, 1), (5, 1), (190579, 1)]),
  (1937759, 13, [(2, 1), (968879, 1)]),
  (1975427, 2, [(2, 1), (987713, 1)]),
  (1979039, 23, [(2, 1), (17, 1), (58207, 1)]),
  (2013983, 5, [(2, 1), (1006991, 1)]),
  (2034551, 7, [(2, 1), (5, 2), (7, 1), (5813, 1)]),
  (2039351, 13, [(2, 1), (5, 2), (40787, 1)]),
  (2053031, 7, [(2, 1), (5, 1), (7, 1), (139, 1), (211, 1)]),
  (2097047, 10, [(2, 1), (7, 1), (47, 1), (3187, 1)]),
  (2105759, 13, [(2, 1), (73, 1), (14423, 1)]),
  (2127383, 5, [(2, 1), (29, 1), (43, 1), (853, 1)]),
  (2134079, 23, [(2, 1), (17, 1), (23, 1), (2729, 1)]),
  (2138399, 7, [(2, 1), (1069199, 1)]),
  (2157839, 13, [(2, 1), (1078919, 1)]),
  (2186519, 11, [(2, 1), (23, 1), (47533, 1)]),
  (2274407, 5, [(2, 1), (1137203, 1)]),
  (2287823, 5, [(2, 1), (193, 1), (5927, 1)]),
  (2339639, 7, [(2, 1), (7, 1), (167117, 1)]),
  (2622479, 13, [(2, 1), (1311239, 1)]),
  (2671367, 5, [(2, 1), (1335683, 1)]),
  (2676239, 11, [(2, 1), (233, 1), (5743, 1)]),
  (2686319, 11, [(2, 1), (61, 1), (97, 1), (227, 1)]),
  (2753999, 19, [(2, 1), (13, 1), (73, 1), (1451, 1)]),
  (2754599, 7, [(2, 1), (7, 1), (11, 1), (31, 1), (577, 1)]),
  (2864159, 7, [(2, 1), (11, 1), (101, 1), (1289, 1)]),
  (2892671, 11, [(2, 1), (5, 1), (11, 1), (26297, 1)]),
  (2981999, 11, [(2, 1), (1490999, 1)]),
  (3168719, 11, [(2, 1), (7, 1), (226337, 1)]),
  (3344423, 5, [(2, 1), (73, 1), (22907, 1)]),
  (3462911, 11, [(2, 1), (5, 1), (11, 1), (31481, 1)]),
  (3519767, 5, [(2, 1), (79, 1), (22277, 1)]),
  (3824759, 7, [(2, 1), (7, 1), (229, 1), (1193, 1)]),
  (4017599, 11, [(2, 1), (13, 1), (154523, 1)]),
  (4143959, 7, [(2, 1), (7, 1), (13, 1), (22769, 1)]),
  (4226207, 5, [(2, 1), (503, 1), (4201, 1)]),
  (4261319, 17, [(2, 1), (29, 1), (73471, 1)]),
  (4282727, 5, [(2, 1), (7, 1), (509, 1), (601, 1)]),
  (4314383, 5, [(2, 1), (241, 1), (8951, 1)]),
  (5171951, 11, [(2, 1), (5, 2), (7, 2), (2111, 1)]),
  (6614159, 13, [(2, 1), (599, 1), (5521, 1)]),
  (8998991, 11, [(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (29, 1), (31, 1)])
]

private def primeChunks : List (List (ℕ × ℕ × List (ℕ × ℕ))) := [primeTable_0, primeTable_1, primeTable_2, primeTable_3, primeTable_4, primeTable_5, primeTable_6, primeTable_7, primeTable_8, primeTable_9]

private def dagTable_0 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (315527, none),
  (289223, some (315527, [(11, 1), (26293, 1)])),
  (160670, some (289223, [(2, 1), (5, 1), (16067, 1)])),
  (91204, some (160670, [(2, 2), (151, 2)])),
  (350459, none),
  (194690, some (350459, [(2, 1), (5, 1), (19469, 1)])),
  (92416, some (194690, [(2, 8), (19, 2)])),
  (681407, none),
  (260028, some (681407, [(2, 2), (3, 2), (31, 1), (233, 1)])),
  (93636, some (260028, [(2, 2), (3, 4), (17, 2)])),
  (480383, none),
  (455111, some (480383, [(31, 1), (53, 1), (277, 1)])),
  (443111, some (455111, [(71, 1), (79, 2)])),
  (441671, some (443111, [(443, 1), (997, 1)])),
  (431591, some (441671, [(43, 1), (10037, 1)])),
  (430271, some (431591, [(587, 1), (733, 1)])),
  (235010, some (430271, [(2, 1), (5, 1), (71, 1), (331, 1)])),
  (94864, some (235010, [(2, 4), (7, 2), (11, 2)])),
  (1043543, none),
  (869615, some (1043543, [(5, 1), (173923, 1)])),
  (701519, some (869615, [(7, 1), (13, 2), (593, 1)])),
  (676199, some (701519, [(59, 1), (73, 1), (157, 1)])),
  (673919, some (676199, [(349, 1), (1931, 1)])),
  (612359, some (673919, [(11, 1), (179, 1), (311, 1)])),
  (607847, some (612359, [(139, 1), (4373, 1)])),
  (597983, some (607847, [(61, 1), (9803, 1)])),
  (585479, some (597983, [(47, 1), (12457, 1)])),
  (487895, some (585479, [(5, 1), (97579, 1)])),
  (484919, some (487895, [(173, 1), (2803, 1)])),
  (215480, some (484919, [(2, 3), (5, 1), (5387, 1)])),
  (96100, some (215480, [(2, 2), (5, 2), (31, 2)])),
  (585791, none),
  (528737, some (585791, [(11, 1), (71, 1), (677, 1)])),
  (302132, some (528737, [(2, 2), (75533, 1)])),
  (97344, some (302132, [(2, 6), (3, 2), (13, 2)])),
  (406559, none),
  (343679, some (406559, [(7, 1), (29, 1), (1693, 1)])),
  (336473, some (343679, [(47, 1), (7159, 1)])),
  (173648, some (336473, [(2, 4), (10853, 1)])),
  (98596, some (173648, [(2, 2), (157, 2)])),
  (364559, some (406559, [(13, 1), (29, 1), (967, 1)])),
  (195950, some (364559, [(2, 1), (5, 2), (3919, 1)])),
  (99856, some (195950, [(2, 4), (79, 2)])),
  (1482671, none),
  (1441103, some (1482671, [(67, 1), (137, 1), (157, 1)])),
  (1260959, some (1441103, [(7, 1), (180137, 1)])),
  (1087919, some (1260959, [(7, 1), (73, 1), (2129, 1)])),
  (679935, some (1087919, [(3, 1), (5, 1), (45329, 1)])),
  (658657, some (679935, [(31, 1), (21247, 1)])),
  (260532, some (658657, [(2, 2), (3, 2), (7237, 1)])),
  (101124, some (260532, [(2, 2), (3, 2), (53, 2)])),
  (1343327, none),
  (1039415, some (1343327, [(5, 1), (13, 1), (15991, 1)])),
  (1026959, some (1039415, [(83, 1), (12373, 1)])),
  (836135, some (1026959, [(5, 1), (43, 1), (3889, 1)])),
  (253920, some (836135, [(2, 5), (3, 1), (5, 1), (23, 2)])),
  (102400, some (253920, [(2, 12), (5, 2)])),
  (391847, none),
  (389423, some (391847, [(173, 1), (2251, 1)])),
  (340739, some (389423, [(7, 1), (48677, 1)])),
  (330971, some (340739, [(43, 2), (179, 1)])),
  (220646, some (330971, [(2, 1), (110323, 1)])),
  (103684, some (220646, [(2, 2), (7, 2), (23, 2)])),
  (732239, none),
  (305070, some (732239, [(2, 1), (3, 1), (5, 1), (10169, 1)])),
  (104976, some (305070, [(2, 4), (3, 8)])),
  (408959, none),
  (354599, some (408959, [(7, 1), (179, 1), (283, 1)])),
  (336851, some (354599, [(19, 1), (17729, 1)])),
  (187130, some (336851, [(2, 1), (5, 1), (18713, 1)])),
  (106276, some (187130, [(2, 2), (163, 2)])),
  (1051079, none),
  (963479, some (1051079, [(11, 1), (87589, 1)])),
  (960767, some (963479, [(419, 1), (2293, 1)])),
  (861839, some (960767, [(11, 1), (47, 1), (1667, 1)])),
  (705935, some (861839, [(5, 1), (59, 1), (2393, 1)])),
  (701567, some (705935, [(167, 1), (4201, 1)])),
  (218820, some (701567, [(2, 2), (3, 1), (5, 1), (7, 1), (521, 1)])),
  (107584, some (218820, [(2, 6), (41, 2)])),
  (1640879, none),
  (1549703, some (1640879, [(17, 1), (91159, 1)])),
  (1291415, some (1549703, [(5, 1), (258283, 1)])),
  (1199159, some (1291415, [(13, 1), (92243, 1)])),
  (1192319, some (1199159, [(179, 1), (6661, 1)])),
  (1190039, some (1192319, [(809, 1), (1471, 1)])),
  (1186799, some (1190039, [(421, 1), (2819, 1)])),
  (1118207, some (1186799, [(19, 1), (229, 1), (257, 1)])),
  (1059239, some (1118207, [(31, 1), (47, 1), (727, 1)])),
  (375192, some (1059239, [(2, 3), (3, 5), (193, 1)])),
  (108900, some (375192, [(2, 2), (3, 2), (5, 2), (11, 2)])),
  (545231, none),
  (492239, some (545231, [(11, 1), (73, 1), (613, 1)])),
  (480479, some (492239, [(41, 1), (11719, 1)])),
  (216162, some (480479, [(2, 1), (3, 3), (4003, 1)])),
  (110224, some (216162, [(2, 4), (83, 2)])),
  (684287, none),
  (621071, some (684287, [(11, 1), (131, 1), (431, 1)])),
  (570503, some (621071, [(17, 1), (37, 1), (907, 1)])),
  (475415, some (570503, [(5, 1), (95083, 1)])),
  (466559, some (475415, [(53, 1), (8803, 1)]))
]

private def dagTable_1 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (448223, some (466559, [(59, 1), (71, 1), (107, 1)])),
  (438839, some (448223, [(47, 1), (9337, 1)])),
  (436559, some (438839, [(211, 1), (2069, 1)])),
  (196398, some (436559, [(2, 1), (3, 3), (3637, 1)])),
  (111556, some (196398, [(2, 2), (167, 2)])),
  (1399679, none),
  (1264439, some (1399679, [(11, 1), (71, 1), (1619, 1)])),
  (1053695, some (1264439, [(5, 1), (210739, 1)])),
  (800735, some (1053695, [(5, 1), (13, 1), (97, 1), (127, 1)])),
  (746327, some (800735, [(23, 1), (37, 1), (877, 1)])),
  (740543, some (746327, [(131, 1), (5653, 1)])),
  (738719, some (740543, [(607, 1), (1217, 1)])),
  (704381, some (738719, [(29, 1), (107, 1), (227, 1)])),
  (378650, some (704381, [(2, 1), (5, 2), (7573, 1)])),
  (112896, some (378650, [(2, 8), (3, 2), (7, 2)])),
  (426407, none),
  (390863, some (426407, [(11, 1), (35533, 1)])),
  (341999, some (390863, [(7, 1), (48857, 1)])),
  (324881, some (341999, [(19, 1), (17099, 1)])),
  (216586, some (324881, [(2, 1), (108293, 1)])),
  (114244, some (216586, [(2, 2), (13, 4)])),
  (610439, none),
  (590063, some (610439, [(29, 1), (20347, 1)])),
  (295026, some (590063, [(2, 1), (3, 1), (49171, 1)])),
  (115600, some (295026, [(2, 4), (5, 2), (17, 2)])),
  (486539, none),
  (322706, some (486539, [(2, 1), (317, 1), (509, 1)])),
  (116964, some (322706, [(2, 2), (3, 4), (19, 2)])),
  (448199, none),
  (240410, some (448199, [(2, 1), (5, 1), (29, 1), (829, 1)])),
  (118336, some (240410, [(2, 6), (43, 2)])),
  (665279, none),
  (210720, some (665279, [(2, 5), (3, 1), (5, 1), (439, 1)])),
  (119716, some (210720, [(2, 2), (173, 2)])),
  (982871, none),
  (819055, some (982871, [(5, 1), (163811, 1)])),
  (351012, some (819055, [(2, 2), (3, 1), (29251, 1)])),
  (121104, some (351012, [(2, 4), (3, 2), (29, 2)])),
  (4017599, none),
  (3105815, some (4017599, [(5, 1), (17, 1), (61, 1), (599, 1)])),
  (3068759, some (3105815, [(83, 1), (36973, 1)])),
  (3065087, some (3068759, [(1283, 1), (2389, 1)])),
  (2375375, some (3065087, [(5, 3), (31, 1), (613, 1)])),
  (2078447, some (2375375, [(7, 1), (296921, 1)])),
  (2006399, some (2078447, [(37, 1), (211, 1), (257, 1)])),
  (1988687, some (2006399, [(113, 1), (17599, 1)])),
  (1969463, some (1988687, [(103, 1), (19121, 1)])),
  (1917599, some (1969463, [(37, 1), (51827, 1)])),
  (1589015, some (1917599, [(5, 1), (199, 1), (1597, 1)])),
  (1576847, some (1589015, [(131, 1), (12037, 1)])),
  (1408319, some (1576847, [(11, 2), (103, 1), (113, 1)])),
  (991655, some (1408319, [(5, 1), (7, 1), (29, 1), (977, 1)])),
  (982367, some (991655, [(107, 1), (9181, 1)])),
  (888743, some (982367, [(17, 1), (23, 1), (2273, 1)])),
  (740615, some (888743, [(5, 1), (148123, 1)])),
  (678887, some (740615, [(11, 1), (61717, 1)])),
  (630383, some (678887, [(13, 1), (48491, 1)])),
  (625679, some (630383, [(137, 1), (4567, 1)])),
  (616919, some (625679, [(71, 1), (8689, 1)])),
  (613799, some (616919, [(211, 1), (2909, 1)])),
  (487775, some (613799, [(5, 2), (109, 1), (179, 1)])),
  (467429, some (487775, [(23, 1), (20323, 1)])),
  (311618, some (467429, [(2, 1), (155809, 1)])),
  (122500, some (311618, [(2, 2), (5, 4), (7, 2)])),
  (895247, none),
  (882743, some (895247, [(71, 1), (12433, 1)])),
  (809171, some (882743, [(11, 1), (73561, 1)])),
  (272250, some (809171, [(2, 1), (3, 2), (5, 3), (11, 2)])),
  (123904, some (272250, [(2, 10), (11, 2)])),
  (1137263, none),
  (1129631, some (1137263, [(151, 1), (7481, 1)])),
  (964607, some (1129631, [(7, 1), (41, 1), (3361, 1)])),
  (808703, some (964607, [(7, 1), (23, 1), (5023, 1)])),
  (322230, some (808703, [(2, 1), (3, 1), (5, 1), (23, 1), (467, 1)])),
  (125316, some (322230, [(2, 2), (3, 2), (59, 2)])),
  (804383, none),
  (773711, some (804383, [(41, 1), (113, 1), (167, 1)])),
  (695519, some (773711, [(11, 1), (53, 1), (1193, 1)])),
  (248340, some (695519, [(2, 2), (3, 1), (5, 1), (4139, 1)])),
  (126736, some (248340, [(2, 4), (89, 2)])),
  (451103, none),
  (225546, some (451103, [(2, 1), (3, 1), (37591, 1)])),
  (128164, some (225546, [(2, 2), (179, 2)])),
  (1447343, none),
  (1244159, some (1447343, [(7, 2), (25391, 1)])),
  (476376, some (1244159, [(2, 3), (3, 1), (23, 1), (863, 1)])),
  (129600, some (476376, [(2, 6), (3, 4), (5, 2)])),
  (536609, none),
  (230600, some (536609, [(2, 3), (5, 2), (1153, 1)])),
  (131044, some (230600, [(2, 2), (181, 2)])),
  (958007, none),
  (798335, some (958007, [(5, 1), (159667, 1)])),
  (323360, some (798335, [(2, 5), (5, 1), (43, 1), (47, 1)])),
  (132496, some (323360, [(2, 4), (7, 2), (13, 2)])),
  (616223, none),
  (609839, some (616223, [(97, 1), (6287, 1)])),
  (344252, some (609839, [(2, 2), (89, 1), (967, 1)])),
  (133956, some (344252, [(2, 2), (3, 2), (61, 2)])),
  (643439, none),
  (628079, some (643439, [(41, 1), (15319, 1)]))
]

private def dagTable_2 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (282582, some (628079, [(2, 1), (3, 3), (5233, 1)])),
  (135424, some (282582, [(2, 8), (23, 2)])),
  (952559, none),
  (749615, some (952559, [(5, 1), (17, 1), (8819, 1)])),
  (745559, some (749615, [(193, 1), (3863, 1)])),
  (607943, some (745559, [(7, 2), (19, 1), (653, 1)])),
  (506615, some (607943, [(5, 1), (101323, 1)])),
  (493247, some (506615, [(37, 1), (13331, 1)])),
  (305318, some (493247, [(2, 1), (13, 1), (11743, 1)])),
  (136900, some (305318, [(2, 2), (5, 2), (37, 2)])),
  (951047, none),
  (883103, some (951047, [(13, 1), (67931, 1)])),
  (643895, some (883103, [(5, 1), (7, 1), (18397, 1)])),
  (631919, some (643895, [(53, 1), (11923, 1)])),
  (400178, some (631919, [(2, 1), (19, 1), (10531, 1)])),
  (138384, some (400178, [(2, 4), (3, 2), (31, 2)])),
  (1163759, none),
  (932375, some (1163759, [(5, 3), (7459, 1)])),
  (927767, some (932375, [(211, 1), (4397, 1)])),
  (748175, some (927767, [(5, 2), (29927, 1)])),
  (740879, some (748175, [(103, 1), (7193, 1)])),
  (714599, some (740879, [(53, 1), (97, 1), (139, 1)])),
  (285816, some (714599, [(2, 3), (3, 1), (11909, 1)])),
  (139876, some (285816, [(2, 2), (11, 2), (17, 2)])),
  (646271, none),
  (286638, some (646271, [(2, 1), (3, 1), (11, 1), (43, 1), (101, 1)])),
  (141376, some (286638, [(2, 6), (47, 2)])),
  (731807, none),
  (436106, some (731807, [(2, 1), (11, 1), (43, 1), (461, 1)])),
  (142884, some (436106, [(2, 2), (3, 6), (7, 2)])),
  (954719, none),
  (768935, some (954719, [(5, 1), (29, 1), (5303, 1)])),
  (366140, some (768935, [(2, 2), (5, 1), (18307, 1)])),
  (144400, some (366140, [(2, 4), (5, 2), (19, 2)])),
  (633599, none),
  (256710, some (633599, [(2, 1), (3, 1), (5, 1), (43, 1), (199, 1)])),
  (145924, some (256710, [(2, 2), (191, 2)])),
  (2157839, none),
  (1791935, some (2157839, [(5, 1), (443, 1), (809, 1)])),
  (1461935, some (1791935, [(5, 1), (47, 1), (6221, 1)])),
  (1107755, some (1461935, [(5, 1), (11, 2), (1831, 1)])),
  (425970, some (1107755, [(2, 1), (3, 2), (5, 1), (4733, 1)])),
  (147456, some (425970, [(2, 14), (3, 2)])),
  (738263, none),
  (718799, some (738263, [(37, 1), (19427, 1)])),
  (715007, some (718799, [(199, 1), (3593, 1)])),
  (602459, some (715007, [(11, 2), (13, 1), (383, 1)])),
  (568973, some (602459, [(17, 1), (33469, 1)])),
  (262100, some (568973, [(2, 2), (5, 2), (2621, 1)])),
  (148996, some (262100, [(2, 2), (193, 2)])),
  (519287, none),
  (517703, some (519287, [(461, 1), (1123, 1)])),
  (515759, some (517703, [(317, 1), (1627, 1)])),
  (294716, some (515759, [(2, 2), (73679, 1)])),
  (150544, some (294716, [(2, 4), (97, 2)])),
  (1143071, none),
  (947855, some (1143071, [(5, 1), (293, 1), (647, 1)])),
  (806663, some (947855, [(11, 1), (13, 1), (5641, 1)])),
  (785399, some (806663, [(37, 1), (21227, 1)])),
  (777599, some (785399, [(101, 1), (7699, 1)])),
  (516242, some (777599, [(2, 1), (359, 1), (719, 1)])),
  (152100, some (516242, [(2, 2), (3, 2), (5, 2), (13, 2)])),
  (355726, some (609839, [(2, 1), (7, 1), (25409, 1)])),
  (153664, some (355726, [(2, 6), (7, 4)])),
  (811799, none),
  (807503, some (811799, [(197, 1), (4099, 1)])),
  (706559, some (807503, [(7, 1), (100937, 1)])),
  (273048, some (706559, [(2, 3), (3, 1), (31, 1), (367, 1)])),
  (155236, some (273048, [(2, 2), (197, 2)])),
  (2105759, none),
  (1835183, some (2105759, [(7, 1), (409, 1), (641, 1)])),
  (1828991, some (1835183, [(311, 1), (5881, 1)])),
  (1637999, some (1828991, [(11, 1), (43, 1), (3463, 1)])),
  (1444703, some (1637999, [(13, 1), (19, 1), (5849, 1)])),
  (1414559, some (1444703, [(47, 1), (30097, 1)])),
  (1380839, some (1414559, [(41, 1), (33679, 1)])),
  (1334783, some (1380839, [(29, 1), (46027, 1)])),
  (1086911, some (1334783, [(7, 1), (23, 1), (43, 1), (157, 1)])),
  (498882, some (1086911, [(2, 1), (3, 1), (17, 1), (67, 1), (73, 1)])),
  (156816, some (498882, [(2, 4), (3, 4), (11, 2)])),
  (702239, none),
  (608279, some (702239, [(7, 1), (113, 1), (769, 1)])),
  (606719, some (608279, [(739, 1), (821, 1)])),
  (538439, some (606719, [(11, 1), (31, 1), (1579, 1)])),
  (499967, some (538439, [(13, 1), (38459, 1)])),
  (417911, some (499967, [(13, 1), (17, 1), (31, 1), (61, 1)])),
  (278606, some (417911, [(2, 1), (139303, 1)])),
  (158404, some (278606, [(2, 2), (199, 2)])),
  (1221503, none),
  (1214951, some (1221503, [(191, 1), (6361, 1)])),
  (979775, some (1214951, [(5, 2), (39191, 1)])),
  (399090, some (979775, [(2, 1), (3, 1), (5, 1), (53, 1), (251, 1)])),
  (160000, some (399090, [(2, 8), (5, 4)])),
  (630863, none),
  (622031, some (630863, [(71, 1), (8761, 1)])),
  (414686, some (622031, [(2, 1), (207343, 1)])),
  (161604, some (414686, [(2, 2), (3, 2), (67, 2)])),
  (909089, none),
  (319392, some (909089, [(2, 5), (3, 2), (1109, 1)])),
  (163216, some (319392, [(2, 4), (101, 2)]))
]

private def dagTable_3 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (809087, none),
  (772799, some (809087, [(31, 1), (97, 1), (257, 1)])),
  (710879, some (772799, [(13, 1), (149, 1), (367, 1)])),
  (651629, some (710879, [(11, 1), (59239, 1)])),
  (347528, some (651629, [(2, 3), (43441, 1)])),
  (164836, some (347528, [(2, 2), (7, 2), (29, 2)])),
  (1498319, none),
  (1477439, some (1498319, [(71, 1), (20809, 1)])),
  (506856, some (1477439, [(2, 3), (3, 1), (7, 2), (431, 1)])),
  (166464, some (506856, [(2, 6), (3, 2), (17, 2)])),
  (995903, none),
  (373890, some (995903, [(2, 1), (3, 1), (5, 1), (11, 2), (103, 1)])),
  (168100, some (373890, [(2, 2), (5, 2), (41, 2)])),
  (861599, none),
  (738479, some (861599, [(7, 3), (2153, 1)])),
  (692759, some (738479, [(19, 3), (101, 1)])),
  (689519, some (692759, [(229, 1), (3011, 1)])),
  (646703, some (689519, [(19, 1), (101, 1), (337, 1)])),
  (508895, some (646703, [(5, 1), (17, 1), (5987, 1)])),
  (332102, some (508895, [(2, 1), (47, 1), (3533, 1)])),
  (169744, some (332102, [(2, 4), (103, 2)])),
  (1937759, none),
  (1608935, some (1937759, [(5, 1), (439, 1), (733, 1)])),
  (1474847, some (1608935, [(11, 1), (134077, 1)])),
  (1211615, some (1474847, [(5, 1), (71, 1), (3413, 1)])),
  (468390, some (1211615, [(2, 1), (3, 1), (5, 1), (13, 1), (1201, 1)])),
  (171396, some (468390, [(2, 2), (3, 4), (23, 2)])),
  (1170119, none),
  (1086527, some (1170119, [(13, 1), (83579, 1)])),
  (871409, some (1086527, [(7, 1), (11, 1), (11317, 1)])),
  (374600, some (871409, [(2, 3), (5, 2), (1873, 1)])),
  (173056, some (374600, [(2, 10), (13, 2)])),
  (706919, none),
  (647999, some (706919, [(11, 1), (58909, 1)])),
  (354710, some (647999, [(2, 1), (5, 1), (79, 1), (449, 1)])),
  (174724, some (354710, [(2, 2), (11, 2), (19, 2)])),
  (1545473, none),
  (712100, some (1545473, [(2, 2), (5, 2), (7121, 1)])),
  (176400, some (712100, [(2, 4), (3, 2), (5, 2), (7, 2)])),
  (1035959, none),
  (984143, some (1035959, [(19, 1), (51797, 1)])),
  (978119, some (984143, [(167, 1), (5857, 1)])),
  (975839, some (978119, [(571, 1), (1709, 1)])),
  (909719, some (975839, [(23, 1), (37, 1), (1069, 1)])),
  (742007, some (909719, [(7, 2), (19, 1), (797, 1)])),
  (618335, some (742007, [(5, 1), (123667, 1)])),
  (583967, some (618335, [(17, 1), (34351, 1)])),
  (570023, some (583967, [(41, 1), (13903, 1)])),
  (313130, some (570023, [(2, 1), (5, 1), (173, 1), (181, 1)])),
  (178084, some (313130, [(2, 2), (211, 2)])),
  (1789343, none),
  (1538159, some (1789343, [(7, 2), (31391, 1)])),
  (1529147, some (1538159, [(173, 1), (8839, 1)])),
  (1274285, some (1529147, [(5, 1), (254857, 1)])),
  (363600, some (1274285, [(2, 4), (3, 2), (5, 2), (101, 1)])),
  (179776, some (363600, [(2, 6), (53, 2)])),
  (1051007, none),
  (1008149, some (1051007, [(41, 1), (67, 1), (367, 1)])),
  (465282, some (1008149, [(2, 1), (3, 2), (25849, 1)])),
  (181476, some (465282, [(2, 2), (3, 2), (71, 2)])),
  (874103, none),
  (870959, some (874103, [(307, 1), (2837, 1)])),
  (863207, some (870959, [(113, 1), (7639, 1)])),
  (752543, some (863207, [(11, 1), (37, 1), (43, 2)])),
  (358266, some (752543, [(2, 1), (3, 1), (29, 2), (71, 1)])),
  (183184, some (358266, [(2, 4), (107, 2)])),
  (2676239, none),
  (2484431, some (2676239, [(17, 1), (59, 1), (2477, 1)])),
  (2322863, some (2484431, [(17, 1), (107, 1), (1277, 1)])),
  (1996799, some (2322863, [(7, 2), (40751, 1)])),
  (1864223, some (1996799, [(19, 1), (59, 1), (1663, 1)])),
  (1760639, some (1864223, [(17, 1), (103567, 1)])),
  (1463399, some (1760639, [(7, 1), (19, 1), (11003, 1)])),
  (1460159, some (1463399, [(541, 1), (2699, 1)])),
  (1380719, some (1460159, [(29, 1), (47, 1), (1013, 1)])),
  (1377143, some (1380719, [(439, 1), (3137, 1)])),
  (1374119, some (1377143, [(557, 1), (2467, 1)])),
  (1361519, some (1374119, [(109, 1), (12491, 1)])),
  (1009775, some (1361519, [(5, 2), (13, 2), (239, 1)])),
  (967679, some (1009775, [(23, 1), (42073, 1)])),
  (410780, some (967679, [(2, 2), (5, 1), (19, 1), (23, 1), (47, 1)])),
  (184900, some (410780, [(2, 2), (5, 2), (43, 2)])),
  (2671367, none),
  (2480543, some (2671367, [(13, 1), (190811, 1)])),
  (1904255, some (2480543, [(5, 1), (17, 1), (43, 1), (521, 1)])),
  (1811687, some (1904255, [(23, 1), (227, 1), (347, 1)])),
  (1808663, some (1811687, [(821, 1), (2203, 1)])),
  (1336775, some (1808663, [(5, 2), (11, 1), (4861, 1)])),
  (1241279, some (1336775, [(13, 1), (95483, 1)])),
  (558522, some (1241279, [(2, 1), (3, 3), (10343, 1)])),
  (186624, some (558522, [(2, 8), (3, 6)])),
  (1897199, none),
  (1835063, some (1897199, [(61, 1), (67, 1), (449, 1)])),
  (1636583, some (1835063, [(13, 1), (31, 2), (131, 1)])),
  (1593479, some (1636583, [(37, 1), (43067, 1)])),
  (1566863, some (1593479, [(59, 1), (26557, 1)])),
  (1293095, some (1566863, [(5, 1), (107, 1), (2417, 1)])),
  (1200719, some (1293095, [(13, 1), (92363, 1)])),
  (1050623, some (1200719, [(7, 1), (150089, 1)])),
  (809255, some (1050623, [(5, 1), (23, 1), (31, 1), (227, 1)]))
]

private def dagTable_4 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (751439, some (809255, [(13, 1), (57803, 1)])),
  (677039, some (751439, [(11, 1), (61, 1), (1009, 1)])),
  (596999, some (677039, [(13, 1), (19, 1), (2417, 1)])),
  (396206, some (596999, [(2, 1), (397, 1), (499, 1)])),
  (188356, some (396206, [(2, 2), (7, 2), (31, 2)])),
  (1025807, none),
  (945503, some (1025807, [(13, 1), (257, 1), (283, 1)])),
  (836459, some (945503, [(13, 1), (37, 2), (47, 1)])),
  (371720, some (836459, [(2, 3), (5, 1), (9293, 1)])),
  (190096, some (371720, [(2, 4), (109, 2)])),
  (1030919, none),
  (944999, some (1030919, [(11, 1), (85909, 1)])),
  (491672, some (944999, [(2, 3), (41, 1), (1499, 1)])),
  (191844, some (491672, [(2, 2), (3, 2), (73, 2)])),
  (1588859, none),
  (523620, some (1588859, [(2, 2), (3, 2), (5, 1), (2909, 1)])),
  (193600, some (523620, [(2, 6), (5, 2), (11, 2)])),
  (620567, none),
  (609023, some (620567, [(53, 1), (11491, 1)])),
  (393266, some (609023, [(2, 1), (31, 1), (6343, 1)])),
  (195364, some (393266, [(2, 2), (13, 2), (17, 2)])),
  (1852559, none),
  (1796999, some (1852559, [(61, 1), (89, 1), (331, 1)])),
  (1647239, some (1796999, [(11, 1), (149749, 1)])),
  (1592303, some (1647239, [(29, 1), (54907, 1)])),
  (1312895, some (1592303, [(5, 1), (97, 1), (2707, 1)])),
  (1190783, some (1312895, [(11, 1), (103, 1), (1051, 1)])),
  (567020, some (1190783, [(2, 2), (5, 1), (28351, 1)])),
  (197136, some (567020, [(2, 4), (3, 2), (37, 2)])),
  (1498223, none),
  (1375751, some (1498223, [(13, 1), (97, 1), (1091, 1)])),
  (1042415, some (1375751, [(5, 1), (11, 2), (1723, 1)])),
  (863735, some (1042415, [(5, 1), (227, 1), (761, 1)])),
  (855167, some (863735, [(101, 1), (8467, 1)])),
  (736799, some (855167, [(7, 1), (67, 1), (1571, 1)])),
  (639359, some (736799, [(7, 1), (149, 1), (613, 1)])),
  (349670, some (639359, [(2, 1), (5, 1), (73, 1), (479, 1)])),
  (198916, some (349670, [(2, 2), (223, 2)])),
  (800399, none),
  (466886, some (800399, [(2, 1), (7, 1), (33349, 1)])),
  (200704, some (466886, [(2, 12), (7, 2)])),
  (2339639, none),
  (2222639, some (2339639, [(19, 1), (116981, 1)])),
  (2087039, some (2222639, [(17, 1), (293, 1), (419, 1)])),
  (1734719, some (2087039, [(7, 1), (19, 1), (13043, 1)])),
  (1439015, some (1734719, [(5, 1), (277, 1), (1039, 1)])),
  (1424807, some (1439015, [(101, 1), (14107, 1)])),
  (1323023, some (1424807, [(13, 1), (101771, 1)])),
  (661506, some (1323023, [(2, 1), (3, 1), (110251, 1)])),
  (202500, some (661506, [(2, 2), (3, 4), (5, 4)])),
  (1905791, none),
  (1713959, some (1905791, [(13, 1), (31, 1), (4253, 1)])),
  (1706279, some (1713959, [(229, 1), (7451, 1)])),
  (1564079, some (1706279, [(11, 1), (142189, 1)])),
  (1417247, some (1564079, [(13, 1), (41, 1), (2659, 1)])),
  (1280903, some (1417247, [(13, 1), (37, 1), (2663, 1)])),
  (1276559, some (1280903, [(317, 1), (4027, 1)])),
  (1184543, some (1276559, [(17, 1), (59, 1), (1181, 1)])),
  (973055, some (1184543, [(5, 1), (71, 1), (2741, 1)])),
  (399372, some (973055, [(2, 2), (3, 1), (23, 1), (1447, 1)])),
  (204304, some (399372, [(2, 4), (113, 2)])),
  (870911, none),
  (787919, some (870911, [(11, 1), (83, 1), (863, 1)])),
  (724607, some (787919, [(13, 1), (139, 1), (401, 1)])),
  (362298, some (724607, [(2, 1), (3, 1), (60383, 1)])),
  (206116, some (362298, [(2, 2), (227, 2)])),
  (1294031, none),
  (1132271, some (1294031, [(7, 1), (161753, 1)])),
  (629030, some (1132271, [(2, 1), (5, 1), (62903, 1)])),
  (207936, some (629030, [(2, 6), (3, 2), (19, 2)])),
  (368696, some (732239, [(2, 3), (17, 1), (2711, 1)])),
  (209764, some (368696, [(2, 2), (229, 2)])),
  (1867319, none),
  (1863959, some (1867319, [(701, 1), (2659, 1)])),
  (1801799, some (1863959, [(29, 1), (62131, 1)])),
  (1798691, some (1801799, [(769, 1), (2339, 1)])),
  (1607969, some (1798691, [(11, 2), (97, 1), (137, 1)])),
  (531432, some (1607969, [(2, 3), (3, 2), (11, 2), (61, 1)])),
  (211600, some (531432, [(2, 4), (5, 2), (23, 2)])),
  (1252799, none),
  (689870, some (1252799, [(2, 1), (5, 1), (149, 1), (463, 1)])),
  (213444, some (689870, [(2, 2), (3, 2), (7, 2), (11, 2)])),
  (3168719, none),
  (2610815, some (3168719, [(5, 1), (89, 1), (5867, 1)])),
  (2107535, some (2610815, [(5, 1), (31, 1), (13597, 1)])),
  (2092127, some (2107535, [(137, 1), (15271, 1)])),
  (2001959, some (2092127, [(37, 1), (61, 1), (887, 1)])),
  (1998719, some (2001959, [(829, 1), (2411, 1)])),
  (1661303, some (1998719, [(7, 1), (19, 1), (12491, 1)])),
  (1384415, some (1661303, [(5, 1), (276883, 1)])),
  (1380287, some (1384415, [(367, 1), (3761, 1)])),
  (1335599, some (1380287, [(47, 1), (157, 1), (181, 1)])),
  (445080, some (1335599, [(2, 3), (3, 1), (5, 1), (3709, 1)])),
  (215296, some (445080, [(2, 8), (29, 2)])),
  (3519767, none),
  (3507503, some (3519767, [(293, 1), (11971, 1)])),
  (3501959, some (3507503, [(727, 1), (4817, 1)])),
  (3385199, some (3501959, [(29, 1), (116731, 1)])),
  (3194831, some (3385199, [(19, 1), (181, 1), (929, 1)])),
  (2795471, some (3194831, [(7, 1), (399353, 1)]))
]

private def dagTable_5 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (2419967, some (2795471, [(11, 1), (17, 1), (12941, 1)])),
  (2208239, some (2419967, [(11, 1), (367, 1), (547, 1)])),
  (1980959, some (2208239, [(17, 1), (19, 1), (6133, 1)])),
  (1444415, some (1980959, [(5, 1), (7, 1), (41269, 1)])),
  (1399247, some (1444415, [(31, 1), (45137, 1)])),
  (1068815, some (1399247, [(5, 1), (11, 1), (19433, 1)])),
  (381660, some (1068815, [(2, 2), (3, 1), (5, 1), (6361, 1)])),
  (217156, some (381660, [(2, 2), (233, 2)])),
  (1849319, none),
  (1832399, some (1849319, [(109, 1), (16811, 1)])),
  (1823039, some (1832399, [(199, 1), (9161, 1)])),
  (1762727, some (1823039, [(53, 1), (79, 1), (421, 1)])),
  (1760063, some (1762727, [(1213, 1), (1451, 1)])),
  (1705031, some (1760063, [(31, 1), (55001, 1)])),
  (1583231, some (1705031, [(13, 1), (121787, 1)])),
  (1423799, some (1583231, [(13, 1), (31, 1), (3533, 1)])),
  (686432, some (1423799, [(2, 5), (19, 1), (1129, 1)])),
  (219024, some (686432, [(2, 4), (3, 4), (13, 2)])),
  (1224479, none),
  (489768, some (1224479, [(2, 3), (3, 1), (20407, 1)])),
  (220900, some (489768, [(2, 2), (5, 2), (47, 2)])),
  (1556759, none),
  (1297295, some (1556759, [(5, 1), (259459, 1)])),
  (1020935, some (1297295, [(5, 1), (17, 1), (12011, 1)])),
  (947999, some (1020935, [(13, 1), (72923, 1)])),
  (906047, some (947999, [(29, 1), (157, 1), (199, 1)])),
  (449706, some (906047, [(2, 1), (3, 1), (241, 1), (311, 1)])),
  (222784, some (449706, [(2, 6), (59, 2)])),
  (1838591, none),
  (1441295, some (1838591, [(5, 1), (23, 1), (83, 1), (151, 1)])),
  (1261127, some (1441295, [(7, 1), (180161, 1)])),
  (1257383, some (1261127, [(373, 1), (3371, 1)])),
  (1047815, some (1257383, [(5, 1), (209563, 1)])),
  (575210, some (1047815, [(2, 1), (5, 1), (97, 1), (593, 1)])),
  (224676, some (575210, [(2, 2), (3, 2), (79, 2)])),
  (1333247, some (1335599, [(953, 1), (1399, 1)])),
  (949325, some (1333247, [(5, 2), (13, 1), (23, 1), (127, 1)])),
  (542468, some (949325, [(2, 2), (135617, 1)])),
  (226576, some (542468, [(2, 4), (7, 2), (17, 2)])),
  (909119, none),
  (880679, some (909119, [(31, 1), (28409, 1)])),
  (878399, some (880679, [(491, 1), (1789, 1)])),
  (875999, some (878399, [(449, 1), (1951, 1)])),
  (870011, some (875999, [(149, 1), (5839, 1)])),
  (401526, some (870011, [(2, 1), (3, 2), (22307, 1)])),
  (228484, some (401526, [(2, 2), (239, 2)])),
  (2981999, none),
  (2737919, some (2981999, [(19, 1), (29, 1), (4969, 1)])),
  (2730407, some (2737919, [(383, 1), (7129, 1)])),
  (2502863, some (2730407, [(11, 1), (227533, 1)])),
  (824940, some (2502863, [(2, 2), (3, 2), (5, 1), (4583, 1)])),
  (230400, some (824940, [(2, 10), (3, 2), (5, 2)])),
  (869399, none),
  (408260, some (869399, [(2, 2), (5, 1), (137, 1), (149, 1)])),
  (232324, some (408260, [(2, 2), (241, 2)])),
  (1154159, none),
  (1141247, some (1154159, [(89, 1), (12823, 1)])),
  (499254, some (1141247, [(2, 1), (3, 1), (7, 1), (11887, 1)])),
  (234256, some (499254, [(2, 4), (11, 4)])),
  (1899647, none),
  (1889663, some (1899647, [(193, 1), (9791, 1)])),
  (1687103, some (1889663, [(11, 2), (73, 1), (191, 1)])),
  (1634351, some (1687103, [(31, 1), (52721, 1)])),
  (1631681, some (1634351, [(947, 1), (1723, 1)])),
  (620010, some (1631681, [(2, 1), (3, 2), (5, 1), (83, 2)])),
  (236196, some (620010, [(2, 2), (3, 10)])),
  (1081079, none),
  (480440, some (1081079, [(2, 3), (5, 1), (12011, 1)])),
  (238144, some (480440, [(2, 6), (61, 2)])),
  (1243439, none),
  (607816, some (1243439, [(2, 3), (11, 1), (6907, 1)])),
  (240100, some (607816, [(2, 2), (5, 2), (7, 4)])),
  (1975427, none),
  (694368, some (1975427, [(2, 5), (3, 2), (2411, 1)])),
  (242064, some (694368, [(2, 4), (3, 2), (41, 2)])),
  (2754599, none),
  (2525039, some (2754599, [(11, 1), (229549, 1)])),
  (2078735, some (2525039, [(5, 1), (83, 1), (5009, 1)])),
  (2070599, some (2078735, [(263, 1), (7873, 1)])),
  (2001551, some (2070599, [(29, 1), (69019, 1)])),
  (1645055, some (2001551, [(5, 1), (73, 1), (4507, 1)])),
  (1298759, some (1645055, [(7, 1), (11, 1), (101, 1), (167, 1)])),
  (1290383, some (1298759, [(157, 1), (8219, 1)])),
  (1070495, some (1290383, [(5, 1), (347, 1), (617, 1)])),
  (488060, some (1070495, [(2, 2), (5, 1), (23, 1), (1061, 1)])),
  (244036, some (488060, [(2, 2), (13, 2), (19, 2)])),
  (948671, none),
  (775655, some (948671, [(5, 1), (53, 1), (2927, 1)])),
  (507422, some (775655, [(2, 1), (53, 1), (4787, 1)])),
  (246016, some (507422, [(2, 8), (31, 2)])),
  (1577759, none),
  (1343951, some (1577759, [(7, 1), (37, 1), (5189, 1)])),
  (634542, some (1343951, [(2, 1), (3, 1), (17, 1), (6221, 1)])),
  (248004, some (634542, [(2, 2), (3, 2), (83, 2)])),
  (2034551, none),
  (1695455, some (2034551, [(5, 1), (339091, 1)])),
  (605460, some (1695455, [(2, 2), (3, 1), (5, 1), (10091, 1)])),
  (250000, some (605460, [(2, 4), (5, 6)])),
  (2287823, none),
  (2001839, some (2287823, [(7, 1), (285977, 1)]))
]

private def dagTable_6 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (1850999, some (2001839, [(19, 1), (37, 1), (2633, 1)])),
  (1846799, some (1850999, [(499, 1), (3701, 1)])),
  (1683671, some (1846799, [(11, 1), (269, 1), (569, 1)])),
  (1357775, some (1683671, [(5, 2), (54311, 1)])),
  (1214543, some (1357775, [(11, 1), (41, 1), (2693, 1)])),
  (1062719, some (1214543, [(7, 1), (151817, 1)])),
  (442770, some (1062719, [(2, 1), (3, 1), (5, 1), (14759, 1)])),
  (252004, some (442770, [(2, 2), (251, 2)])),
  (8998991, none),
  (8709119, some (8998991, [(53, 1), (73, 1), (2251, 1)])),
  (8535407, some (8709119, [(71, 1), (239, 1), (503, 1)])),
  (7854743, some (8535407, [(13, 1), (113, 1), (5347, 1)])),
  (6545615, some (7854743, [(5, 1), (1309123, 1)])),
  (5398535, some (6545615, [(5, 1), (97, 1), (11131, 1)])),
  (5392199, some (5398535, [(1013, 1), (5323, 1)])),
  (5343071, some (5392199, [(109, 1), (49019, 1)])),
  (4754399, some (5343071, [(13, 1), (23, 1), (15901, 1)])),
  (3678935, some (4754399, [(5, 1), (13, 1), (56599, 1)])),
  (3624767, some (3678935, [(67, 1), (54101, 1)])),
  (2904575, some (3624767, [(5, 2), (223, 1), (521, 1)])),
  (1960175, some (2904575, [(5, 2), (7, 1), (23, 1), (487, 1)])),
  (1949879, some (1960175, [(193, 1), (10103, 1)])),
  (1624895, some (1949879, [(5, 1), (324979, 1)])),
  (1313879, some (1624895, [(7, 1), (17, 1), (61, 1), (181, 1)])),
  (875918, some (1313879, [(2, 1), (437959, 1)])),
  (254016, some (875918, [(2, 6), (3, 4), (7, 2)])),
  (1705679, none),
  (1492463, some (1705679, [(7, 1), (213209, 1)])),
  (1442711, some (1492463, [(61, 1), (67, 1), (353, 1)])),
  (1439591, some (1442711, [(563, 1), (2557, 1)])),
  (1406831, some (1439591, [(43, 1), (32717, 1)])),
  (1345247, some (1406831, [(23, 2), (2543, 1)])),
  (1074215, some (1345247, [(5, 1), (23, 1), (9341, 1)])),
  (1049759, some (1074215, [(43, 1), (24413, 1)])),
  (514842, some (1049759, [(2, 1), (3, 1), (53, 1), (1619, 1)])),
  (256036, some (514842, [(2, 2), (11, 2), (23, 2)])),
  (875519, none),
  (755951, some (875519, [(7, 1), (79, 1), (1367, 1)])),
  (503966, some (755951, [(2, 1), (251983, 1)])),
  (258064, some (503966, [(2, 4), (127, 2)])),
  (1792319, none),
  (1736279, some (1792319, [(31, 1), (56009, 1)])),
  (1732103, some (1736279, [(467, 1), (3709, 1)])),
  (866046, some (1732103, [(2, 1), (3, 1), (144341, 1)])),
  (260100, some (866046, [(2, 2), (3, 2), (5, 2), (17, 2)])),
  (1876223, none),
  (1861439, some (1876223, [(127, 1), (14657, 1)])),
  (1440335, some (1861439, [(5, 1), (13, 1), (22159, 1)])),
  (1420799, some (1440335, [(73, 1), (19463, 1)])),
  (524286, some (1420799, [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)])),
  (262144, some (524286, [(2, 18)])),
  (4314383, none),
  (3295655, some (4314383, [(5, 1), (11, 1), (59921, 1)])),
  (3292007, some (3295655, [(1637, 1), (2011, 1)])),
  (3017663, some (3292007, [(11, 1), (274333, 1)])),
  (3013631, some (3017663, [(991, 1), (3041, 1)])),
  (2150015, some (3013631, [(5, 1), (7, 1), (47, 1), (1307, 1)])),
  (1735535, some (2150015, [(5, 1), (31, 1), (11197, 1)])),
  (1663199, some (1735535, [(23, 1), (72313, 1)])),
  (1268735, some (1663199, [(5, 1), (13, 1), (131, 1), (149, 1)])),
  (1264799, some (1268735, [(353, 1), (3583, 1)])),
  (1226039, some (1264799, [(61, 1), (101, 1), (199, 1)])),
  (1185143, some (1226039, [(29, 1), (40867, 1)])),
  (1182719, some (1185143, [(677, 1), (1747, 1)])),
  (1173353, some (1182719, [(127, 1), (9239, 1)])),
  (464148, some (1173353, [(2, 2), (3, 2), (12893, 1)])),
  (264196, some (464148, [(2, 2), (257, 2)])),
  (1302911, none),
  (1144319, some (1302911, [(11, 1), (23, 1), (4523, 1)])),
  (762878, some (1144319, [(2, 1), (381439, 1)])),
  (266256, some (762878, [(2, 4), (3, 2), (43, 2)])),
  (1191719, none),
  (1171799, some (1191719, [(59, 1), (19861, 1)])),
  (561392, some (1171799, [(2, 4), (13, 1), (2699, 1)])),
  (268324, some (561392, [(2, 2), (7, 2), (37, 2)])),
  (1300127, none),
  (1296863, some (1300127, [(463, 1), (2801, 1)])),
  (720470, some (1296863, [(2, 1), (5, 1), (72047, 1)])),
  (270400, some (720470, [(2, 6), (5, 2), (13, 2)])),
  (5171951, none),
  (5004287, some (5171951, [(37, 1), (211, 1), (641, 1)])),
  (4365599, some (5004287, [(7, 1), (431, 1), (1447, 1)])),
  (3618815, some (4365599, [(5, 1), (199, 1), (3637, 1)])),
  (3004799, some (3618815, [(7, 1), (31, 1), (61, 1), (227, 1)])),
  (2988959, some (3004799, [(191, 1), (15649, 1)])),
  (2951519, some (2988959, [(79, 1), (37361, 1)])),
  (2451815, some (2951519, [(5, 1), (439, 1), (1117, 1)])),
  (2406359, some (2451815, [(53, 1), (45403, 1)])),
  (2387999, some (2406359, [(131, 1), (18229, 1)])),
  (2384807, some (2387999, [(1193, 1), (1999, 1)])),
  (2186063, some (2384807, [(11, 1), (198733, 1)])),
  (1879199, some (2186063, [(7, 2), (38351, 1)])),
  (737736, some (1879199, [(2, 3), (3, 1), (59, 1), (521, 1)])),
  (272484, some (737736, [(2, 2), (3, 4), (29, 2)])),
  (1095551, none),
  (536082, some (1095551, [(2, 1), (3, 1), (47, 1), (1901, 1)])),
  (274576, some (536082, [(2, 4), (131, 2)])),
  (1236383, none),
  (486030, some (1236383, [(2, 1), (3, 1), (5, 1), (17, 1), (953, 1)])),
  (276676, some (486030, [(2, 2), (263, 2)]))
]

private def dagTable_7 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (2134079, none),
  (1771895, some (2134079, [(5, 1), (389, 1), (911, 1)])),
  (1767047, some (1771895, [(397, 1), (4451, 1)])),
  (883518, some (1767047, [(2, 1), (3, 1), (147253, 1)])),
  (278784, some (883518, [(2, 8), (3, 2), (11, 2)])),
  (1829519, none),
  (621270, some (1829519, [(2, 1), (3, 4), (5, 1), (13, 1), (59, 1)])),
  (280900, some (621270, [(2, 2), (5, 2), (53, 2)])),
  (3462911, none),
  (3107687, some (3462911, [(11, 1), (47, 1), (6011, 1)])),
  (3057503, some (3107687, [(61, 1), (50123, 1)])),
  (2993759, some (3057503, [(47, 1), (63697, 1)])),
  (2576639, some (2993759, [(13, 1), (17, 1), (89, 1), (131, 1)])),
  (2556383, some (2576639, [(127, 1), (20129, 1)])),
  (2061575, some (2556383, [(5, 2), (82463, 1)])),
  (1729847, some (2061575, [(7, 2), (43, 1), (821, 1)])),
  (1441535, some (1729847, [(5, 1), (288307, 1)])),
  (1208627, some (1441535, [(7, 1), (23, 1), (7507, 1)])),
  (1009841, some (1208627, [(7, 2), (37, 1), (557, 1)])),
  (673226, some (1009841, [(2, 1), (336613, 1)])),
  (283024, some (673226, [(2, 4), (7, 2), (19, 2)])),
  (4282727, none),
  (3925823, some (4282727, [(11, 1), (356893, 1)])),
  (3921839, some (3925823, [(1777, 1), (2207, 1)])),
  (3904847, some (3921839, [(233, 1), (16759, 1)])),
  (3551999, some (3904847, [(11, 1), (137, 1), (2357, 1)])),
  (3355799, some (3551999, [(19, 1), (239, 1), (739, 1)])),
  (3345863, some (3355799, [(349, 1), (9587, 1)])),
  (3341999, some (3345863, [(1307, 1), (2557, 1)])),
  (3068519, some (3341999, [(19, 1), (29, 1), (5569, 1)])),
  (2812799, some (3068519, [(11, 1), (255709, 1)])),
  (2563319, some (2812799, [(11, 1), (199, 1), (1171, 1)])),
  (2557619, some (2563319, [(491, 1), (5209, 1)])),
  (729000, some (2557619, [(2, 3), (3, 6), (5, 3)])),
  (285156, some (729000, [(2, 2), (3, 2), (89, 2)])),
  (954623, none),
  (947039, some (954623, [(127, 1), (7457, 1)])),
  (868109, some (947039, [(11, 1), (78919, 1)])),
  (578738, some (868109, [(2, 1), (289369, 1)])),
  (287296, some (578738, [(2, 6), (67, 2)])),
  (2753999, none),
  (2495471, some (2753999, [(11, 1), (89, 1), (2549, 1)])),
  (2261519, some (2495471, [(13, 1), (41, 1), (4243, 1)])),
  (2257919, some (2261519, [(809, 1), (2791, 1)])),
  (2109071, some (2257919, [(17, 1), (97, 1), (1279, 1)])),
  (1795079, some (2109071, [(11, 1), (13, 1), (12553, 1)])),
  (1782119, some (1795079, [(139, 1), (12821, 1)])),
  (1485095, some (1782119, [(5, 1), (297019, 1)])),
  (1361327, some (1485095, [(11, 1), (123757, 1)])),
  (1358543, some (1361327, [(631, 1), (2153, 1)])),
  (508416, some (1358543, [(2, 9), (3, 1), (331, 1)])),
  (289444, some (508416, [(2, 2), (269, 2)])),
  (2686319, none),
  (1050372, some (2686319, [(2, 2), (3, 2), (163, 1), (179, 1)])),
  (291600, some (1050372, [(2, 4), (3, 6), (5, 2)])),
  (928799, none),
  (515990, some (928799, [(2, 1), (5, 1), (51599, 1)])),
  (293764, some (515990, [(2, 2), (271, 2)])),
  (3344423, none),
  (3065711, some (3344423, [(11, 1), (278701, 1)])),
  (2547455, some (3065711, [(5, 1), (577, 1), (883, 1)])),
  (2542847, some (2547455, [(641, 1), (3967, 1)])),
  (1967615, some (2542847, [(5, 1), (13, 1), (30271, 1)])),
  (1469103, some (1967615, [(3, 1), (251, 1), (1951, 1)])),
  (1466359, some (1469103, [(727, 1), (2017, 1)])),
  (628428, some (1466359, [(2, 2), (3, 1), (52369, 1)])),
  (295936, some (628428, [(2, 10), (17, 2)])),
  (2622479, none),
  (2595623, some (2622479, [(97, 1), (26759, 1)])),
  (2579039, some (2595623, [(157, 1), (16427, 1)])),
  (2077415, some (2579039, [(5, 1), (29, 1), (14327, 1)])),
  (2073959, some (2077415, [(773, 1), (2683, 1)])),
  (2059007, some (2073959, [(139, 1), (14813, 1)])),
  (949220, some (2059007, [(2, 2), (5, 1), (31, 1), (1531, 1)])),
  (298116, some (949220, [(2, 2), (3, 2), (7, 2), (13, 2)])),
  (1561279, none),
  (586116, some (1561279, [(2, 2), (3, 7), (67, 1)])),
  (300304, some (586116, [(2, 4), (137, 2)])),
  (6614159, none),
  (5499815, some (6614159, [(5, 1), (619, 1), (1777, 1)])),
  (4678223, some (5499815, [(11, 2), (23, 1), (41, 2)])),
  (4093439, some (4678223, [(7, 1), (584777, 1)])),
  (3897599, some (4093439, [(31, 1), (59, 1), (2131, 1)])),
  (3015935, some (3897599, [(5, 1), (13, 1), (46399, 1)])),
  (2783807, some (3015935, [(13, 1), (197, 1), (1087, 1)])),
  (2696783, some (2783807, [(31, 1), (86993, 1)])),
  (2359679, some (2696783, [(7, 1), (337097, 1)])),
  (2347199, some (2359679, [(191, 1), (12289, 1)])),
  (2216783, some (2347199, [(17, 1), (130399, 1)])),
  (1939679, some (2216783, [(7, 1), (277097, 1)])),
  (727110, some (1939679, [(2, 1), (3, 3), (5, 1), (2693, 1)])),
  (302500, some (727110, [(2, 2), (5, 4), (11, 2)])),
  (3824759, none),
  (3187295, some (3824759, [(5, 1), (637459, 1)])),
  (2545295, some (3187295, [(5, 1), (23, 1), (22133, 1)])),
  (2520719, some (2545295, [(103, 1), (24473, 1)])),
  (2339999, some (2520719, [(17, 1), (59, 1), (2333, 1)])),
  (1933631, some (2339999, [(7, 1), (17, 1), (16249, 1)])),
  (913002, some (1933631, [(2, 1), (3, 1), (17, 1), (8951, 1)])),
  (304704, some (913002, [(2, 6), (3, 2), (23, 2)]))
]

private def dagTable_8 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (1034879, none),
  (539048, some (1034879, [(2, 3), (43, 1), (1567, 1)])),
  (306916, some (539048, [(2, 2), (277, 2)])),
  (2097047, none),
  (1747535, some (2097047, [(5, 1), (349507, 1)])),
  (1440935, some (1747535, [(5, 1), (97, 1), (2971, 1)])),
  (1414199, some (1440935, [(53, 1), (26683, 1)])),
  (1178495, some (1414199, [(5, 1), (235699, 1)])),
  (603290, some (1178495, [(2, 1), (5, 1), (23, 1), (43, 1), (61, 1)])),
  (309136, some (603290, [(2, 4), (139, 2)])),
  (1526687, none),
  (841070, some (1526687, [(2, 1), (5, 1), (151, 1), (557, 1)])),
  (311364, some (841070, [(2, 2), (3, 4), (31, 2)])),
  (1722599, none),
  (902936, some (1722599, [(2, 3), (59, 1), (1913, 1)])),
  (313600, some (902936, [(2, 8), (5, 2), (7, 2)])),
  (1643123, none),
  (554700, some (1643123, [(2, 2), (3, 1), (5, 2), (43, 2)])),
  (315844, some (554700, [(2, 2), (281, 2)])),
  (2186519, none),
  (2183039, some (2186519, [(821, 1), (2659, 1)])),
  (909570, some (2183039, [(2, 1), (3, 1), (5, 1), (30319, 1)])),
  (318096, some (909570, [(2, 4), (3, 2), (47, 2)])),
  (1406159, none),
  (1022975, some (1406159, [(5, 2), (17, 1), (29, 1), (83, 1)])),
  (562610, some (1022975, [(2, 1), (5, 1), (127, 1), (443, 1)])),
  (320356, some (562610, [(2, 2), (283, 2)])),
  (1979039, none),
  (649350, some (1979039, [(2, 1), (3, 3), (5, 2), (13, 1), (37, 1)])),
  (322624, some (649350, [(2, 6), (71, 2)])),
  (2892671, none),
  (2583167, some (2892671, [(17, 1), (47, 1), (53, 1), (61, 1)])),
  (1074800, some (2583167, [(2, 4), (5, 2), (2687, 1)])),
  (324900, some (1074800, [(2, 2), (3, 2), (5, 2), (19, 2)])),
  (1516871, none),
  (1408511, some (1516871, [(13, 1), (108347, 1)])),
  (1345679, some (1408511, [(31, 1), (83, 1), (523, 1)])),
  (754508, some (1345679, [(2, 2), (53, 1), (3559, 1)])),
  (327184, some (754508, [(2, 4), (11, 2), (13, 2)])),
  (1205999, none),
  (1203089, some (1205999, [(499, 1), (2411, 1)])),
  (687476, some (1203089, [(2, 2), (171869, 1)])),
  (329476, some (687476, [(2, 2), (7, 2), (41, 2)])),
  (2864159, none),
  (2378735, some (2864159, [(5, 1), (389, 1), (1223, 1)])),
  (991110, some (2378735, [(2, 1), (3, 1), (5, 1), (33037, 1)])),
  (331776, some (991110, [(2, 12), (3, 4)])),
  (2013983, none),
  (1744919, some (2013983, [(11, 1), (41, 1), (53, 1), (73, 1)])),
  (1741823, some (1744919, [(739, 1), (2357, 1)])),
  (1678511, some (1741823, [(47, 1), (71, 1), (503, 1)])),
  (1630847, some (1678511, [(67, 1), (101, 1), (241, 1)])),
  (1307999, some (1630847, [(7, 1), (11, 1), (16987, 1)])),
  (621186, some (1307999, [(2, 1), (3, 1), (19, 1), (5449, 1)])),
  (334084, some (621186, [(2, 2), (17, 4)])),
  (4226207, none),
  (3609599, some (4226207, [(7, 1), (41, 1), (12577, 1)])),
  (3414143, some (3609599, [(23, 1), (79, 1), (1879, 1)])),
  (3409919, some (3414143, [(1087, 1), (3137, 1)])),
  (2866199, some (3409919, [(7, 1), (71, 1), (73, 1), (79, 1)])),
  (2837999, some (2866199, [(101, 1), (28099, 1)])),
  (2669519, some (2837999, [(19, 1), (109, 1), (1289, 1)])),
  (2653463, some (2669519, [(167, 1), (15889, 1)])),
  (2583599, some (2653463, [(37, 1), (69827, 1)])),
  (2045255, some (2583599, [(5, 1), (19, 1), (21529, 1)])),
  (2012207, some (2045255, [(61, 1), (32987, 1)])),
  (2008943, some (2012207, [(823, 1), (2441, 1)])),
  (837030, some (2008943, [(2, 1), (3, 1), (5, 1), (27901, 1)])),
  (336400, some (837030, [(2, 4), (5, 2), (29, 2)])),
  (2138399, none),
  (2050967, some (2138399, [(29, 1), (197, 1), (359, 1)])),
  (1709135, some (2050967, [(5, 1), (341827, 1)])),
  (1692599, some (1709135, [(103, 1), (16433, 1)])),
  (865136, some (1692599, [(2, 4), (139, 1), (389, 1)])),
  (338724, some (865136, [(2, 2), (3, 2), (97, 2)])),
  (1609079, none),
  (1605983, some (1609079, [(659, 1), (2437, 1)])),
  (1572479, some (1605983, [(47, 1), (33457, 1)])),
  (686180, some (1572479, [(2, 2), (5, 1), (11, 1), (3119, 1)])),
  (341056, some (686180, [(2, 6), (73, 2)])),
  (2127383, none),
  (2068559, some (2127383, [(37, 2), (1511, 1)])),
  (603000, some (2068559, [(2, 3), (3, 2), (5, 3), (67, 1)])),
  (343396, some (603000, [(2, 2), (293, 2)])),
  (2039351, none),
  (1693205, some (2039351, [(5, 1), (397, 1), (853, 1)])),
  (1128802, some (1693205, [(2, 1), (564401, 1)])),
  (345744, some (1128802, [(2, 4), (3, 2), (7, 4)])),
  (2274407, none),
  (2237663, some (2274407, [(61, 1), (36683, 1)])),
  (2234399, some (2237663, [(977, 1), (2287, 1)])),
  (1846559, some (2234399, [(11, 1), (13, 1), (37, 1), (349, 1)])),
  (1823399, some (1846559, [(79, 1), (23081, 1)])),
  (1792951, some (1823399, [(59, 1), (30389, 1)])),
  (768396, some (1792951, [(2, 2), (3, 1), (64033, 1)])),
  (348100, some (768396, [(2, 2), (5, 2), (59, 2)])),
  (1477979, none),
  (718976, some (1477979, [(2, 7), (41, 1), (137, 1)])),
  (350464, some (718976, [(2, 8), (37, 2)])),
  (2053031, none)
]

private def dagTable_9 : List (ℕ × Option (ℕ × List (ℕ × ℕ))) := [
  (2048591, some (2053031, [(523, 1), (3917, 1)])),
  (1017582, some (2048591, [(2, 1), (3, 1), (181, 1), (937, 1)])),
  (352836, some (1017582, [(2, 2), (3, 6), (11, 2)])),
  (4143959, none),
  (3936743, some (4143959, [(19, 1), (207197, 1)])),
  (3931871, some (3936743, [(1021, 1), (3851, 1)])),
  (3042455, some (3931871, [(5, 1), (13, 1), (46807, 1)])),
  (2997647, some (3042455, [(67, 1), (44741, 1)])),
  (2594999, some (2997647, [(11, 1), (17, 1), (13877, 1)])),
  (2465231, some (2594999, [(19, 1), (129749, 1)])),
  (2455631, some (2465231, [(263, 1), (9337, 1)])),
  (2148671, some (2455631, [(7, 1), (306953, 1)])),
  (692880, some (2148671, [(2, 4), (3, 1), (5, 1), (2887, 1)])),
  (355216, some (692880, [(2, 4), (149, 2)])),
  (1831679, none),
  (1727879, some (1831679, [(19, 1), (211, 1), (431, 1)])),
  (1723679, some (1727879, [(461, 1), (3739, 1)])),
  (1473407, some (1723679, [(13, 1), (17, 1), (59, 1), (113, 1)])),
  (1347539, some (1473407, [(17, 1), (31, 1), (2557, 1)])),
  (708392, some (1347539, [(2, 3), (73, 1), (1213, 1)])),
  (357604, some (708392, [(2, 2), (13, 2), (23, 2)])),
  (4261319, none),
  (3357431, some (4261319, [(7, 2), (11, 1), (6229, 1)])),
  (3352751, some (3357431, [(883, 1), (3797, 1)])),
  (1289430, some (3352751, [(2, 1), (3, 2), (5, 1), (14327, 1)])),
  (360000, some (1289430, [(2, 6), (3, 2), (5, 4)]))
]

private def dagChunks : List (List (ℕ × Option (ℕ × List (ℕ × ℕ)))) := [dagTable_0, dagTable_1, dagTable_2, dagTable_3, dagTable_4, dagTable_5, dagTable_6, dagTable_7, dagTable_8, dagTable_9]


private def checkPrimeChunks (s : NSet) : List (List (ℕ × ℕ × List (ℕ × ℕ))) → Option NSet
  | [] => some s
  | c :: cs => match checkPrimeTable s c with
    | none => none
    | some s' => checkPrimeChunks s' cs

private lemma checkPrimeChunks_sound (s : NSet) (cs : List (List (ℕ × ℕ × List (ℕ × ℕ)))) (s' : NSet)
    (hs : ∀ x < LIMIT, s.memFuel FUEL x = true → x.Prime)
    (hcheck : checkPrimeChunks s cs = some s') :
    ∀ x < LIMIT, s'.memFuel FUEL x = true → x.Prime := by
  induction cs generalizing s with
  | nil => simp [checkPrimeChunks] at hcheck; subst hcheck; exact hs
  | cons c rest ih =>
    unfold checkPrimeChunks at hcheck
    cases hc : checkPrimeTable s c with
    | none => simp [hc] at hcheck
    | some s1 =>
      simp only [hc] at hcheck
      exact ih s1 (checkPrimeTable_sound s c s1 hs hc) hcheck

private def checkDagChunks (pSet rSet : NSet) : List (List (ℕ × Option (ℕ × List (ℕ × ℕ)))) → Option NSet
  | [] => some rSet
  | c :: cs => match checkDag pSet rSet c with
    | none => none
    | some rSet' => checkDagChunks pSet rSet' cs

private lemma checkDagChunks_sound (pSet rSet : NSet) (cs : List (List (ℕ × Option (ℕ × List (ℕ × ℕ))))) (rSet' : NSet)
    (hpSet : ∀ x < LIMIT, pSet.memFuel FUEL x = true → x.Prime)
    (hrSet : ∀ x < LIMIT, rSet.memFuel FUEL x = true → ∃ k p, p.Prime ∧ f^[k] x = p)
    (hcheck : checkDagChunks pSet rSet cs = some rSet') :
    ∀ x < LIMIT, rSet'.memFuel FUEL x = true → ∃ k p, p.Prime ∧ f^[k] x = p := by
  induction cs generalizing rSet with
  | nil => simp [checkDagChunks] at hcheck; subst hcheck; exact hrSet
  | cons c rest ih =>
    unfold checkDagChunks at hcheck
    cases hc : checkDag pSet rSet c with
    | none => simp [hc] at hcheck
    | some r1 =>
      simp only [hc] at hcheck
      exact ih r1 (checkDag_sound pSet rSet c r1 hpSet hrSet hc) hcheck

private def verifyAll : Bool :=
  match checkPrimeChunks (NSet.empty.insertFuel FUEL 2) primeChunks with
  | none => false
  | some pSet =>
    match checkDagChunks pSet NSet.empty dagChunks with
    | none => false
    | some rSet => checkRange rSet 150

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma verifyAll_true : verifyAll = true := rfl

private lemma all_reach : ∀ k < 150, ∃ s p, p.Prime ∧ f^[s] ((302 + 2 * k) ^ 2) = p := by
  have h := verifyAll_true
  unfold verifyAll at h
  cases hp : checkPrimeChunks (NSet.empty.insertFuel FUEL 2) primeChunks with
  | none => simp [hp] at h
  | some pSet =>
    simp only [hp] at h
    cases hd : checkDagChunks pSet NSet.empty dagChunks with
    | none => simp [hd] at h
    | some rSet =>
      simp only [hd] at h
      have hpSound : ∀ x < LIMIT, pSet.memFuel FUEL x = true → x.Prime := by
        refine checkPrimeChunks_sound (NSet.empty.insertFuel FUEL 2) primeChunks pSet ?_ hp
        intro x hxlt hx
        rw [NSet.memFuel_insertFuel FUEL .empty 2 x (by decide) hxlt, NSet.memFuel_empty] at hx
        simp at hx; subst hx; exact Nat.prime_two
      have hrSound : ∀ x < LIMIT, rSet.memFuel FUEL x = true → ∃ s p, p.Prime ∧ f^[s] x = p :=
        checkDagChunks_sound pSet NSet.empty dagChunks rSet hpSound
          (fun x _ hx => by simp [NSet.memFuel_empty] at hx) hd
      intro k hk
      have hlt : (302 + 2 * k) ^ 2 < LIMIT := by
        have : 302 + 2 * k ≤ 600 := by omega
        have : (302 + 2 * k) ^ 2 ≤ 600 ^ 2 := Nat.pow_le_pow_left this 2
        have h600 : 600 ^ 2 < LIMIT := by decide
        omega
      exact hrSound _ hlt (checkRange_sound rSet 150 h k hk)

lemma main_aux :
    ∀ m : ℕ, 300 < m → m ≤ 600 → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
      (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B := by
  intro m hm_lo hm_hi hm2 heven
  have hm_even : Even m := (Nat.even_pow.mp heven).1
  obtain ⟨r, hr⟩ := hm_even
  have hk_lt : r - 151 < 150 := by omega
  have hm_eq : m = 302 + 2 * (r - 151) := by omega
  have hm2' : 2 ≤ (302 + 2 * (r - 151)) ^ 2 := by rw [← hm_eq]; omega
  rw [hm_eq]
  exact bounded_of_reach_prime hm2' (all_reach (r - 151) hk_lt)


end Erdos409StepAux

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos409StepAux.main_aux

