import OMAReductions.R_mo_497324_R1_H1_R1_H2_R1_H2_R1

/-
MathOverflow 497324. The eleven moduli are the published examples of OEIS
A344202. Uses order_dvd_iff and shift_test of @kumagi in R1.H1.R1.
The first hit 154 modulo 683 was used in PR 385663.
-/
namespace OMA.ShiftedGcd

open OMA.R_mo_497324_R1_H1_R1

def D (n : ℕ) : ℕ := Nat.gcd (2^n-1) (3^(n+1)-1)

private def reduced (a q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % q
  | k+1, e =>
    let x := reduced a q k (e/2)
    (x^2 * a^(e%2)) % q

private theorem reduce_eq (a q k e : ℕ) (he : e < 2^k) :
    reduced a q k e = a^e % q := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this,reduced]
  | succ k ih =>
    have hl : e/2 < 2^k := by rw [pow_succ] at he; omega
    rw [reduced, ih _ hl, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
    rw [Nat.mul_comm (e/2), Nat.div_add_mod]

private def ok (a q e : ℕ) : Bool :=
  decide (e < 2^48 ∧ reduced a q 48 e = 1 % q)

private theorem ok_iff (a q e : ℕ) (ha : 1 < a) :
    ok a q e = true ↔ e < 2^48 ∧ q ∣ a^e-1 := by
  rw [ok, decide_eq_true_eq]
  have h1 : 1 ≤ a^e := Nat.one_le_pow _ _ (by omega)
  apply and_congr_right
  intro he
  rw [reduce_eq _ _ _ _ he, ← Nat.modEq_iff_dvd' h1]
  exact eq_comm

private abbrev certified (q : ℕ) :=
  (500 < q ∧ q < 501^2 ∧ q.Coprime (Nat.factorial 500)) ∨ (q ≤ 500 ∧ q.Prime)

private theorem certified_prime (q : ℕ) (h : certified q) : q.Prime := by
  rcases h with ⟨lo,hi,hc⟩|h
  · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hu hd
    have hs : q.sqrt < 501 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
    have mfac := Nat.dvd_factorial (by omega : 0 < m) (show m ≤ 500 by omega)
    have g := Nat.dvd_gcd hd mfac
    rw [show q.gcd (Nat.factorial 500) = 1 from hc] at g
    have := Nat.eq_one_of_dvd_one g
    omega
  · exact h.2

private theorem prime_mem (L : List ℕ) (hl : ∀ p ∈ L, Nat.Prime p)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons p L ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · have hp := hl p (by simp)
      exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h)

private theorem localPeriod (q d : ℕ) (L : List ℕ)
    (her : ok 2 q d = true) (htr : ok 3 q d = true)
    (fac : L.prod = d)
    (test : (L.all fun p => decide (certified p ∧ ¬(ok 2 q (d/p) = true ∧ ok 3 q (d/p) = true))) = true)
    (P : ℕ) : q ∣ Nat.gcd (2^P-1) (3^P-1) ↔ d ∣ P := by
  obtain ⟨hlt,h2⟩ := (ok_iff _ _ _ (by decide)).mp her
  have h3 := ((ok_iff _ _ _ (by decide)).mp htr).2
  have ht (p : ℕ) (hp : p ∈ L) := of_decide_eq_true (List.all_eq_true.mp test p hp)
  let m := (orderOf (2 : ZMod q)).lcm (orderOf (3 : ZMod q))
  have iff' (k : ℕ) : q ∣ Nat.gcd (2^k-1) (3^k-1) ↔ m ∣ k := by
    rw [Nat.dvd_gcd_iff, ← order_dvd_iff 2 k q (by decide), ← order_dvd_iff 3 k q (by decide)]
    norm_num only [Nat.cast_ofNat]
    exact ⟨fun h => Nat.lcm_dvd h.1 h.2,fun h =>
      ⟨dvd_trans (Nat.dvd_lcm_left _ _) h,dvd_trans (Nat.dvd_lcm_right _ _) h⟩⟩
  have hd := (iff' d).mp (Nat.dvd_gcd h2 h3)
  obtain ⟨s,hs⟩ := hd
  have one : s = 1 := by
    by_contra h
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd h
    have hpm : p*m ∣ d := by rw [hs,Nat.mul_comm m];exact Nat.mul_dvd_mul hps (dvd_refl m)
    have hpd : p ∣ d := (dvd_mul_right _ _).trans hpm
    have hpl := prime_mem L (fun r hr => certified_prime r (ht r hr).1) p hp (fac.symm ▸ hpd)
    have hg := (iff' (d/p)).mpr ((Nat.dvd_div_iff_mul_dvd hpd).mpr hpm)
    have hlt' : d/p < 2^48 := (Nat.div_le_self _ _).trans_lt hlt
    obtain ⟨u,v⟩ := Nat.dvd_gcd_iff.mp hg
    exact (ht p hpl).2 ⟨(ok_iff _ _ _ (by decide)).mpr ⟨hlt',u⟩,
      (ok_iff _ _ _ (by decide)).mpr ⟨hlt',v⟩⟩
  rw [iff',hs,one,mul_one]

/-- Every interval of d indices past zero contains a hit, hence detects all
shifts not divisible by d. -/
private theorem force (q n d : ℕ) (L : List ℕ)
    (hn : 0 < n ∧ n ≤ d ∧ d ≤ 2994465557988)
    (hit : ok 2 q n = true ∧ ok 3 q (n+1) = true)
    (her : ok 2 q d = true) (htr : ok 3 q d = true)
    (fac : L.prod = d)
    (test : (L.all fun p => decide (certified p ∧ ¬(ok 2 q (d/p) = true ∧ ok 3 q (d/p) = true))) = true)
    (P N : ℕ)
    (same : ∀ i, N < i → i ≤ N+2994465557988 → D i = D (i+P)) : d ∣ P := by
  have hloc := localPeriod q d L her htr fac test
  have hnq : q ∣ D n := Nat.dvd_gcd
    ((ok_iff _ _ _ (by decide)).mp hit.1).2 ((ok_iff _ _ _ (by decide)).mp hit.2).2
  have translate (i : ℕ) (h : q ∣ D i) (s : ℕ) : q ∣ D (i+s) ↔ d ∣ s :=
    (shift_test (a:=2) (b:=3) (n:=i) (by decide) (by decide) h s).trans (hloc s)
  have pick : ∃ i, N < i ∧ i ≤ N+d ∧ q ∣ D i := by
    have eq := Nat.div_add_mod N d
    have lt := Nat.mod_lt N (show 0 < d by omega)
    by_cases le : N%d < n
    · exact ⟨n+d*(N/d), by omega, by omega, (translate n hnq _).mpr (dvd_mul_right d _)⟩
    · exact ⟨n+(d*(N/d)+d), by omega, by omega,
        (translate n hnq _).mpr (dvd_add (dvd_mul_right d _) (dvd_refl _))⟩
  obtain ⟨i,lo,hi,hq⟩ := pick
  apply (translate i hq P).mp
  rw [← same i lo (by omega)]
  exact hq

/-- The lcm of the eleven certified local periods. -/
def modulus : ℕ := 36368306762915666108308463405626930225527258296974759663908519537927610440

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem restriction (P N : ℕ)
    (same : ∀ i, N < i → i ≤ N+2994465557988 → D i = D (i+P)) :
    modulus ∣ P := by
  have h0 : 682 ∣ P := force 683 154 682
    [2, 11, 31] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h1 : 599478 ∣ P := force 599479 563145 599478
    [2, 3, 11, 31, 293] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h2 : 54195204 ∣ P := force 108390409 9553824 54195204
    [2, 2, 3, 7, 677, 953] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h3 : 74908728 ∣ P := force 149817457 5722704 74908728
    [2, 2, 2, 3, 3, 1019, 1021] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h4 : 666591178 ∣ P := force 666591179 253754424 666591178
    [2, 11, 11, 73, 97, 389] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h5 : 400126946 ∣ P := force 2000634731 64733316 400126946
    [2, 853, 234541] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h6 : 2281142280 ∣ P := force 4562284561 1501752000 2281142280
    [2, 2, 2, 3, 5, 17, 19, 229, 257] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h7 : 3691115022 ∣ P := force 14764460089 2656118010 3691115022
    [2, 3, 7, 7, 1061, 11833] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h8 : 24040333282 ∣ P := force 24040333283 8641225788 24040333282
    [2, 7, 31, 53, 73, 103, 139] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h9 : 835341876930 ∣ P := force 2506025630791 812651281089 835341876930
    [2, 3, 5, 11, 61, 73, 103, 5519] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  have h10 : 2994465557988 ∣ P := force 5988931115977 1005463166544 2994465557988
    [2, 2, 3, 3, 1013, 2311, 35531] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) P N same
  exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10)

theorem witness (P N : ℕ) (hp : ¬ modulus ∣ P) :
    ∃ i, N < i ∧ i ≤ N+2994465557988 ∧ D i ≠ D (i+P) := by
  by_contra! h
  exact hp (restriction P N h)

end OMA.ShiftedGcd

theorem OMA.solution : OMA.R_mo_497324_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro P lo hi
  have hp : ¬ OMA.ShiftedGcd.modulus ∣ P := by
    intro h
    have := Nat.le_of_dvd (show 0 < P by omega) h
    unfold OMA.ShiftedGcd.modulus at this
    omega
  obtain ⟨i,h,_,e⟩ := OMA.ShiftedGcd.witness P 0 hp
  exact ⟨i,h,e⟩
