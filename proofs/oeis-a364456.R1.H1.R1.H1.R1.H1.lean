import OMAReductions.R_oeis_a364456_R1_H1_R1_H1_R1

namespace A364456Cert

-- 1. Fuel-based structural-recursion modular exponentiation

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, m => acc % m
  | f + 1, acc, b, e, m =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux f acc' ((b * b) % m) (e / 2) m

def B350 : ℕ := 2 ^ 175 * 2 ^ 175

lemma B350_eq : B350 = 2 ^ 350 := by unfold B350; rw [← pow_add]

def powMod (b e m : ℕ) : ℕ := powModAux 350 (1 % m) (b % m) e m

private lemma powModAux_eq :
    ∀ (f acc b e m : ℕ), e < 2 ^ f →
      powModAux f acc b e m = (acc * b ^ e) % m
  | 0, acc, b, e, m, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [powModAux]
  | f + 1, acc, b, e, m, he => by
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at he; omega
      rw [powModAux_eq f _ _ _ _ hhalf]
      by_cases hpar : e % 2 = 1
      · simp only [hpar, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod (acc * b), Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        ring_nf
      · simp only [hpar, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul]
        rw [Nat.mul_mod acc, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        ring_nf

lemma powMod_eq {b e m : ℕ} (he : e < B350) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [B350_eq] at he
  rw [powModAux_eq 350 _ _ _ _ he]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

-- 2. Fermat compositeness witness

def checkComp (N : ℕ) : Bool :=
  decide (N < 2) ||
  (decide (2 < N) && (decide (N % 2 = 0) ||
    (decide (N < B350) && (decide (powMod 2 (N - 1) N != 1) ||
      (decide (3 < N) && decide (powMod 3 (N - 1) N != 1))))))

private lemma not_prime_of_powMod {N a : ℕ} (hN : 2 < N) (ha1 : 1 ≤ a) (haN : a < N)
    (hlt : N < B350) (hfail : powMod a (N - 1) N ≠ 1) : ¬ N.Prime := by
  intro hp
  have : Fact N.Prime := ⟨hp⟩
  have ha0 : (a : ZMod N) ≠ 0 := by
    intro h
    have hd : N ∣ a := (ZMod.natCast_eq_zero_iff a N).mp h
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hflt : (a : ZMod N) ^ (N - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hmod : a ^ (N - 1) % N = 1 := by
    have h1 := congrArg ZMod.val hflt
    rw [← Nat.cast_pow, ZMod.val_natCast] at h1
    have h1' : (1 : ZMod N).val = 1 := ZMod.val_one N
    rw [h1'] at h1
    exact h1
  rw [powMod_eq (by omega)] at hfail
  exact hfail hmod

lemma checkComp_sound {N : ℕ} (h : checkComp N = true) : ¬ N.Prime := by
  simp only [checkComp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with hlt2 | ⟨hgt2, hcase⟩
  · intro hp; have := hp.two_le; omega
  · rcases hcase with heven | ⟨hlt, h2 | ⟨hgt3, h3⟩⟩
    · intro hp
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    · exact not_prime_of_powMod hgt2 (by decide) (by omega) hlt h2
    · exact not_prime_of_powMod hgt2 (by decide) (by omega) hlt h3

-- 3. Trial-division base primality checker

def trialLoop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, N =>
    if N < d * d then true
    else if N % d = 0 then false
    else trialLoop f (d + 1) N

def isPrimeBase (N : ℕ) : Bool :=
  decide (2 ≤ N) && trialLoop 1005 2 N

private lemma trialLoop_sound :
    ∀ (f d N : ℕ), trialLoop f d N = true → ∀ x : ℕ, d ≤ x → x * x ≤ N → ¬ x ∣ N
  | 0, _, _, h => by simp [trialLoop] at h
  | f + 1, d, N, h => by
    unfold trialLoop at h
    split at h
    · intro x hdx hx2; nlinarith
    · split at h
      · simp at h
      · rename_i hge hndvd
        intro x hdx hx2
        by_cases hxd : x = d
        · subst hxd; exact fun hd => hndvd (Nat.mod_eq_zero_of_dvd hd)
        · exact trialLoop_sound f (d + 1) N h x (by omega) hx2

lemma isPrimeBase_sound {N : ℕ} (h : isPrimeBase N = true) : N.Prime := by
  simp only [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hloop⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun d hd2 hdsq => ?_⟩
  have hsq : d * d ≤ N := by
    have := Nat.mul_le_mul hdsq hdsq
    exact this.trans (Nat.sqrt_le N)
  exact trialLoop_sound 1005 2 N hloop d hd2 hsq

-- 4. Pocklington primality criterion

def stripOne : ℕ → ℕ → ℕ → ℕ
  | 0, F, _ => F
  | f + 1, F, q => if F % q = 0 then stripOne f (F / q) q else F

def stripFactors : ℕ → List ℕ → ℕ
  | F, [] => F
  | F, q :: qs => stripFactors (stripOne 100 F q) qs

def checkPock (N a F : ℕ) (qs : List ℕ) : Bool :=
  decide (2 ≤ N) && decide (N < B350) && decide (0 < F) &&
  decide ((N - 1) % F = 0) && decide (N < F * F) &&
  decide (stripFactors F qs = 1) &&
  decide (powMod a (N - 1) N = 1) &&
  qs.all (fun q =>
    decide (2 ≤ q) && decide (F % q = 0) &&
    decide (1 ≤ powMod a ((N - 1) / q) N) &&
    decide (Nat.gcd (powMod a ((N - 1) / q) N - 1) N = 1))

private lemma prime_dvd_of_stripOne {p : ℕ} (hp : p.Prime) :
    ∀ (f F q : ℕ), p ∣ F → ¬ p ∣ stripOne f F q → p ∣ q
  | 0, F, q, hF, hn => by simp [stripOne] at hn; exact (hn hF).elim
  | f + 1, F, q, hF, hn => by
    unfold stripOne at hn
    split at hn
    · rename_i hdiv
      have hmul : q * (F / q) = F := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
      by_cases hpq : p ∣ q
      · exact hpq
      · have hFq : p ∣ F / q := (hp.dvd_mul.mp (hmul.symm ▸ hF)).resolve_left hpq
        exact prime_dvd_of_stripOne hp f (F / q) q hFq hn
    · exact (hn hF).elim

private lemma prime_dvd_of_stripFactors {p : ℕ} (hp : p.Prime) :
    ∀ (qs : List ℕ) (F : ℕ), p ∣ F → stripFactors F qs = 1 → ∃ q ∈ qs, p ∣ q
  | [], F, hF, h1 => by
    simp [stripFactors] at h1
    subst h1
    exact absurd (Nat.le_of_dvd (by decide) hF) (by have := hp.two_le; omega)
  | q :: qs, F, hF, h1 => by
    simp only [stripFactors] at h1
    by_cases hrem : p ∣ stripOne 100 F q
    · obtain ⟨q', hq'm, hq'd⟩ := prime_dvd_of_stripFactors hp qs (stripOne 100 F q) hrem h1
      exact ⟨q', List.mem_cons_of_mem q hq'm, hq'd⟩
    · exact ⟨q, List.mem_cons_self, prime_dvd_of_stripOne hp 100 F q hF hrem⟩

lemma checkPock_sound {N a F : ℕ} {qs : List ℕ}
    (hchk : checkPock N a F qs = true) (hqs : ∀ q ∈ qs, q.Prime) : N.Prime := by
  simp only [checkPock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hN2, hNlt⟩, hFpos⟩, hFdvd⟩, hF2⟩, hstrip⟩, hpow1⟩, hall⟩ := hchk
  have hFdvd' : F ∣ N - 1 := Nat.dvd_of_mod_eq_zero hFdvd
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hN2, fun d hd2 hdsq hdN => ?_⟩
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := (Nat.minFac_dvd d).trans hdN
  have hpd : p ≤ d := Nat.minFac_le (by omega)
  have hp2 : p * p ≤ N := (Nat.mul_le_mul hpd hpd).trans ((Nat.mul_le_mul hdsq hdsq).trans (Nat.sqrt_le N))
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := (a : ZMod p)
  have hxpow : x ^ (N - 1) = 1 := by
    have h1 : a ^ (N - 1) % N = 1 := by rw [← powMod_eq (by omega)]; exact hpow1
    have h2 : N ∣ a ^ (N - 1) - 1 := by
      have := Nat.div_add_mod (a ^ (N - 1)) N
      rw [h1] at this
      have hge1 : 1 ≤ a ^ (N - 1) := by omega
      exact ⟨a ^ (N - 1) / N, by omega⟩
    have h3 : p ∣ a ^ (N - 1) - 1 := hpN.trans h2
    have hge1 : 1 ≤ a ^ (N - 1) := by
      have := Nat.div_add_mod (a ^ (N - 1)) N; rw [h1] at this; omega
    have h4 : ((a ^ (N - 1) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h4
    exact h4
  have hord_dvd : orderOf x ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hF_dvd_ord : F ∣ orderOf x := by
    have hord_pos : 0 < orderOf x := by
      by_contra h0
      have h0' : orderOf x = 0 := by omega
      rw [h0', zero_dvd_iff] at hord_dvd
      omega
    rw [← Nat.factorization_le_iff_dvd hFpos.ne' hord_pos.ne']
    intro q
    by_cases hqF : q ∣ F
    · by_cases hqp : q.Prime
      · obtain ⟨q', hq'm, hqq'⟩ := prime_dvd_of_stripFactors hqp qs F hqF hstrip
        have hq'p : q'.Prime := hqs q' hq'm
        have hqq'_eq : q = q' := (Nat.prime_dvd_prime_iff_eq hqp hq'p).mp hqq'
        subst hqq'_eq
        have hqinfo := hall q hq'm
        obtain ⟨⟨⟨hq2, hqF'⟩, hr1⟩, hgcd1⟩ := hqinfo
        have hqN1 : q ∣ N - 1 := (Nat.dvd_of_mod_eq_zero hqF').trans hFdvd'
        have hxne : x ^ ((N - 1) / q) ≠ 1 := by
          intro heq
          have hltq : (N - 1) / q < B350 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
          have hmod : powMod a ((N - 1) / q) N = a ^ ((N - 1) / q) % N := powMod_eq hltq
          set r := powMod a ((N - 1) / q) N
          have hr_cast : (r : ZMod p) = x ^ ((N - 1) / q) := by
            rw [hmod]
            have h1 := Nat.div_add_mod (a ^ ((N - 1) / q)) N
            have h2 := congrArg (Nat.cast (R := ZMod p)) h1
            push_cast at h2
            have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
            rw [hNp, zero_mul, zero_add] at h2
            exact h2
          rw [heq] at hr_cast
          have hsub0 : ((r - 1 : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_sub hr1, hr_cast, Nat.cast_one, sub_self]
          have hpr : p ∣ r - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
          have hpg : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hpr hpN
          rw [hgcd1] at hpg
          have := Nat.le_of_dvd (by decide) hpg
          have := hp.two_le; omega
        have hndvd : ¬ orderOf x ∣ (N - 1) / q := by
          intro hd
          exact hxne (orderOf_dvd_iff_pow_eq_one.mp hd)
        have hN1_ne : N - 1 ≠ 0 := by omega
        have hF_le_N1 : F.factorization q ≤ (N - 1).factorization q :=
          (Nat.factorization_le_iff_dvd hFpos.ne' hN1_ne).mpr hFdvd' q
        have hord_le_N1 : (orderOf x).factorization q ≤ (N - 1).factorization q :=
          (Nat.factorization_le_iff_dvd hord_pos.ne' hN1_ne).mpr hord_dvd q
        have hord_ge_N1 : (N - 1).factorization q ≤ (orderOf x).factorization q := by
          by_contra hlt
          push Not at hlt
          apply hndvd
          have hdiv_pos : 0 < (N - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqN1) (by omega)
          rw [← Nat.factorization_le_iff_dvd hord_pos.ne' hdiv_pos.ne']
          intro r
          have hqmul : q * ((N - 1) / q) = N - 1 := Nat.mul_div_cancel' hqN1
          have hfact := congrArg (fun n => n.factorization r) hqmul
          rw [Nat.factorization_mul hqp.ne_zero hdiv_pos.ne', Finsupp.add_apply] at hfact
          by_cases hrq : r = q
          · subst hrq
            rw [hqp.factorization_self] at hfact
            omega
          · have hq0 : q.factorization r = 0 := by
              rw [hqp.factorization, Finsupp.single_apply, if_neg (Ne.symm hrq)]
            rw [hq0, zero_add] at hfact
            rw [hfact]
            exact (Nat.factorization_le_iff_dvd hord_pos.ne' hN1_ne).mpr hord_dvd r
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime F hqp]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hqF]; exact Nat.zero_le _
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at hxpow
    exact zero_ne_one hxpow
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hord_le_p1 : orderOf x ≤ p - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega) (orderOf_dvd_of_pow_eq_one hflt)
  have hF_le_ord : F ≤ orderOf x :=
    Nat.le_of_dvd (by
      by_contra h0; have h0' : orderOf x = 0 := by omega
      rw [h0', zero_dvd_iff] at hord_dvd; omega) hF_dvd_ord
  have hFp : F < p := by have := hp.two_le; omega
  have hF2p2 : F * F < p * p := Nat.mul_lt_mul'' hFp hFp
  omega

-- 5. Elliptic Curve Primality Proving (ECPP) with trivial |E(F_p)| <= 2*p + 1 bound

def ecDouble (P : ℕ × ℕ × ℕ) (A N : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let X := P.1; let Y := P.2.1; let Z := P.2.2
  let Z2 := (Z * Z) % N
  let Z4 := (Z2 * Z2) % N
  let M := (3 * X * X + A * Z4) % N
  let Y2 := (Y * Y) % N
  let S := (4 * X * Y2) % N
  let X' := (M * M + 2 * N - 2 * S) % N
  let Y4 := (Y2 * Y2) % N
  let Y' := (M * (S + N - X') + 8 * N - 8 * Y4) % N
  let Z' := (2 * Y * Z) % N
  ((X', Y', Z'), (2 * Y) % N)

def ecAdd (P1 P2 : ℕ × ℕ × ℕ) (N : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let X1 := P1.1; let Y1 := P1.2.1; let Z1 := P1.2.2
  let X2 := P2.1; let Y2 := P2.2.1; let Z2 := P2.2.2
  let Z1_2 := (Z1 * Z1) % N
  let Z2_2 := (Z2 * Z2) % N
  let U1 := (X1 * Z2_2) % N
  let U2 := (X2 * Z1_2) % N
  let S1 := (Y1 * Z2_2 % N * Z2) % N
  let S2 := (Y2 * Z1_2 % N * Z1) % N
  let H := (U2 + N - U1) % N
  let R := (S2 + N - S1) % N
  let H2 := (H * H) % N
  let H3 := (H2 * H) % N
  let U1H2 := (U1 * H2) % N
  let X3 := (R * R + 3 * N - H3 - 2 * U1H2) % N
  let Y3 := (R * (U1H2 + N - X3) + N * N - S1 * H3) % N
  let Z3 := (H * Z1 % N * Z2) % N
  ((X3, Y3, Z3), H)

def ecMulFuel : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ) × ℕ
  | 0, _, P, _, N => (P, P.2.2 % N)
  | f + 1, k, P, A, N =>
    if k ≤ 1 then (P, P.2.2 % N)
    else
      let r := ecMulFuel f (k / 2) P A N
      let d1 := ecDouble r.1 A N
      let g1 := (r.2 * d1.2) % N
      if k % 2 = 0 then (d1.1, g1)
      else
        let a1 := ecAdd d1.1 P N
        (a1.1, (g1 * a1.2) % N)

def isNegJac (P Q : ℕ × ℕ × ℕ) (N : ℕ) : Bool :=
  let Zp2 := (P.2.2 * P.2.2) % N
  let Zq2 := (Q.2.2 * Q.2.2) % N
  let Zp3 := (Zp2 * P.2.2) % N
  let Zq3 := (Zq2 * Q.2.2) % N
  decide ((P.1 * Zq2) % N = (Q.1 * Zp2) % N) &&
  decide ((P.2.1 * Zq3 + Q.2.1 * Zp3) % N = 0)

def checkECPP3 (N : ℕ) (Q : ℕ × ℕ × ℕ) (r2 : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  decide (Nat.gcd r2.2 N = 1) && isNegJac r2.1 Q N

def checkECPP2 (N A q : ℕ) (r1 : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  decide (Nat.gcd r1.2 N = 1) && decide (Nat.gcd r1.1.2.2 N = 1) &&
  checkECPP3 N r1.1 (ecMulFuel 350 (q - 1) r1.1 A N)

def checkECPP (N A B k q Px Py : ℕ) : Bool :=
  decide (3 < N) && decide (Nat.gcd 6 N = 1) &&
  decide (Nat.gcd ((4 * A * A * A + 27 * B * B) % N) N = 1) &&
  decide ((Py * Py) % N = (Px * Px * Px + A * Px + B) % N) &&
  decide (5 ≤ q) && decide (4 * N < (q - 1) * (q - 1)) &&
  decide (1 ≤ k) && decide (k < B350) && decide (q < B350) &&
  checkECPP2 N A q (ecMulFuel 350 k (Px % N, Py % N, 1) A N)

private lemma zmod_cast_mod {p N a : ℕ} (hpN : p ∣ N) :
    ((a % N : ℕ) : ZMod p) = (a : ZMod p) := by
  have h1 := Nat.div_add_mod a N
  have h2 := congrArg (Nat.cast (R := ZMod p)) h1
  push_cast at h2
  have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  rw [hNp, zero_mul, zero_add] at h2
  exact h2

private lemma zmod_cast_sub_mod {p N a b c : ℕ} (hpN : p ∣ N) (hle : b ≤ a + c * N) :
    (((a + c * N - b) % N : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  rw [zmod_cast_mod hpN, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff N p).mpr hpN, mul_zero, add_zero]

private lemma zmod_ne_zero_of_gcd_one {p N a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hg : Nat.gcd a N = 1) : (a : ZMod p) ≠ 0 := by
  intro h0
  have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
  have hpg : p ∣ Nat.gcd a N := Nat.dvd_gcd hpa hpN
  rw [hg] at hpg
  have := Nat.le_of_dvd (by decide) hpg
  have := hp.two_le; omega

private lemma zmod_mul_ne_zero_left {p N a b : ℕ} (hpN : p ∣ N)
    (h : (((a * b) % N : ℕ) : ZMod p) ≠ 0) : (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 := by
  rw [zmod_cast_mod hpN, Nat.cast_mul] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

private abbrev shortW {p : ℕ} (A B : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  ⟨0, 0, 0, A, B⟩

private lemma short_nonsingular {p : ℕ} [Fact p.Prime] {A B : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : ZMod p} (heq : (shortW A B).Equation x y) :
    (shortW A B).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hx0, hy0⟩ := h
  simp only [shortW, zero_mul, sub_zero, add_zero] at hx0 hy0
  have hyz : y = 0 := by
    have : (2 : ZMod p) * y = 0 := by linear_combination hy0
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [shortW, zero_mul, add_zero, hyz, zero_pow (by decide : 2 ≠ 0)] at heq
  have hA : A = -3 * x ^ 2 := by linear_combination -hx0
  rw [hA] at heq
  have hB : B = 2 * x ^ 3 := by linear_combination -heq
  apply hdisc
  rw [hA, hB]; ring

private lemma short_card_le {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (A B : ZMod p) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ _ : Fintype (shortW A B).Point, Fintype.card (shortW A B).Point ≤ 2 * p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (shortW A B).Point → Option (ZMod p × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ p / 2))
  have hinj : Function.Injective f := by
    rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) hEq
    · rfl
    · simp [f] at hEq
    · simp [f] at hEq
    · simp only [f, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at hEq
      obtain ⟨hx, hb⟩ := hEq
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h1.1 h2.1 rfl with hy | hy
      · subst hy; rfl
      · simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy
        by_cases hyz : y2 = 0
        · subst hyz; simp at hy; subst hy; rfl
        · exfalso
          have hvpos : 0 < y2.val := Nat.pos_of_ne_zero (fun h => hyz ((ZMod.val_eq_zero y2).mp h))
          have hvlt : y2.val < p := y2.val_lt
          have hnegval : (-y2).val = p - y2.val := by
            rw [ZMod.neg_val, if_neg hyz]
          rw [hy, hnegval] at hb
          omega
  letI : Fintype (shortW A B).Point := Fintype.ofInjective f hinj
  refine ⟨inferInstance, ?_⟩
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hle
  omega

private def JacOn {p : ℕ} [Fact p.Prime] (A B : ZMod p) (P : ℕ × ℕ × ℕ) : Prop :=
  (P.2.2 : ZMod p) ≠ 0 ∧
  (P.2.1 : ZMod p) ^ 2 = (P.1 : ZMod p) ^ 3 + A * (P.1 : ZMod p) * (P.2.2 : ZMod p) ^ 4 +
    B * (P.2.2 : ZMod p) ^ 6

private def jacToPt {p : ℕ} [Fact p.Prime] {A B : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P : ℕ × ℕ × ℕ) (hP : JacOn A B P) :
    (shortW A B).Point :=
  WeierstrassCurve.Affine.Point.some
    ((P.1 : ZMod p) / (P.2.2 : ZMod p) ^ 2)
    ((P.2.1 : ZMod p) / (P.2.2 : ZMod p) ^ 3)
    (short_nonsingular h2 hdisc (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [shortW, zero_mul, add_zero]
      have hZ : (P.2.2 : ZMod p) ≠ 0 := hP.1
      have hEq : (P.2.1 : ZMod p) ^ 2 = (P.1 : ZMod p) ^ 3 + A * (P.1 : ZMod p) * (P.2.2 : ZMod p) ^ 4 +
          B * (P.2.2 : ZMod p) ^ 6 := hP.2
      field_simp [hZ]
      linear_combination hEq))

private lemma ecDouble_sound {p N A_n B_n : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 0 < N)
    (h2 : (2 : ZMod p) ≠ 0)
    (hdisc : 4 * (A_n : ZMod p) ^ 3 + 27 * (B_n : ZMod p) ^ 2 ≠ 0)
    (P : ℕ × ℕ × ℕ) (hP : JacOn (A_n : ZMod p) (B_n : ZMod p) P)
    (hd : ((ecDouble P A_n N).2 : ZMod p) ≠ 0) :
    ∃ hP' : JacOn (A_n : ZMod p) (B_n : ZMod p) (ecDouble P A_n N).1,
      jacToPt h2 hdisc (ecDouble P A_n N).1 hP' =
        jacToPt h2 hdisc P hP + jacToPt h2 hdisc P hP := by
  let A : ZMod p := A_n
  let B : ZMod p := B_n
  let X : ZMod p := P.1; let Y : ZMod p := P.2.1; let Z : ZMod p := P.2.2
  have hZ : Z ≠ 0 := hP.1
  have hEq : Y ^ 2 = X ^ 3 + A * X * Z ^ 4 + B * Z ^ 6 := hP.2
  have h2Y : (2 : ZMod p) * Y ≠ 0 := by
    dsimp [ecDouble] at hd
    rw [zmod_cast_mod hpN] at hd
    push_cast at hd
    exact hd
  -- Cast values of ecDouble components into ZMod p
  set Z2n := (P.2.2 * P.2.2) % N
  set Z4n := (Z2n * Z2n) % N
  set Mn := (3 * P.1 * P.1 + A_n * Z4n) % N
  set Y2n := (P.2.1 * P.2.1) % N
  set Sn := (4 * P.1 * Y2n) % N
  set X'n := (Mn * Mn + 2 * N - 2 * Sn) % N
  set Y4n := (Y2n * Y2n) % N
  set Y'n := (Mn * (Sn + N - X'n) + 8 * N - 8 * Y4n) % N
  set Z'n := (2 * P.2.1 * P.2.2) % N
  have hZ2 : (Z2n : ZMod p) = Z ^ 2 := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hZ4 : (Z4n : ZMod p) = Z ^ 4 := by rw [zmod_cast_mod hpN, Nat.cast_mul, hZ2]; ring
  have hM : (Mn : ZMod p) = 3 * X ^ 2 + A * Z ^ 4 := by
    rw [zmod_cast_mod hpN]; push_cast; rw [hZ4]; ring
  have hY2 : (Y2n : ZMod p) = Y ^ 2 := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hS : (Sn : ZMod p) = 4 * X * Y ^ 2 := by
    rw [zmod_cast_mod hpN]; push_cast; rw [hY2]
  have hSn_lt : Sn < N := Nat.mod_lt _ hN
  have hX'n_lt : X'n < N := Nat.mod_lt _ hN
  have hY4n_lt : Y4n < N := Nat.mod_lt _ hN
  have hX' : (X'n : ZMod p) = (3 * X ^ 2 + A * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2) := by
    have hle : 2 * Sn ≤ Mn * Mn + 2 * N := by omega
    rw [zmod_cast_sub_mod hpN hle]; push_cast; rw [hM, hS]; ring
  have hY4 : (Y4n : ZMod p) = Y ^ 4 := by rw [zmod_cast_mod hpN, Nat.cast_mul, hY2]; ring
  have hY' : (Y'n : ZMod p) = (3 * X ^ 2 + A * Z ^ 4) * (4 * X * Y ^ 2 - (X'n : ZMod p)) - 8 * Y ^ 4 := by
    have hle1 : X'n ≤ Sn + N := by omega
    have hle2 : 8 * Y4n ≤ Mn * (Sn + N - X'n) + 8 * N := by omega
    rw [zmod_cast_sub_mod hpN hle2]
    push_cast
    rw [Nat.cast_sub hle1, Nat.cast_add, (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero, hM, hS, hY4]
  have hZ' : (Z'n : ZMod p) = 2 * Y * Z := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hZ'0 : (Z'n : ZMod p) ≠ 0 := by rw [hZ']; exact mul_ne_zero h2Y hZ
  -- Show affine addition coincides
  let W : WeierstrassCurve.Affine (ZMod p) := shortW A B
  have hy_ne : Y / Z ^ 3 ≠ W.negY (X / Z ^ 2) (Y / Z ^ 3) := by
    simp only [WeierstrassCurve.Affine.negY, W, shortW, zero_mul, sub_zero]
    intro h
    apply h2Y
    have h0 : 2 * (Y / Z ^ 3) = 0 := by linear_combination h
    field_simp [hZ] at h0
    simpa [mul_zero] using h0
  have hPns : W.Nonsingular (X / Z ^ 2) (Y / Z ^ 3) := short_nonsingular h2 hdisc (by
    rw [WeierstrassCurve.Affine.equation_iff]; simp only [W, zero_mul, add_zero]
    field_simp [hZ]; linear_combination hEq)
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (W := W) (h₁ := hPns) hy_ne
  have hY : Y ≠ 0 := right_ne_zero_of_mul h2Y
  have hslope : W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3) =
      (3 * X ^ 2 + A * Z ^ 4) / (2 * Y * Z) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [WeierstrassCurve.Affine.negY, W, zero_mul, add_zero, sub_zero, mul_zero]
    have hden1 : Y / Z ^ 3 - -(Y / Z ^ 3) ≠ 0 := by
      have : Y / Z ^ 3 - -(Y / Z ^ 3) = (2 * Y) / Z ^ 3 := by ring
      rw [this]; exact div_ne_zero h2Y (pow_ne_zero 3 hZ)
    have hden2 : 2 * Y * Z ≠ 0 := mul_ne_zero h2Y hZ
    rw [div_eq_div_iff hden1 hden2]
    field_simp [hZ]
    ring
  have hx_eq : (X'n : ZMod p) / (Z'n : ZMod p) ^ 2 =
      W.addX (X / Z ^ 2) (X / Z ^ 2) (W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3)) := by
    rw [hslope, hX', hZ']
    simp only [WeierstrassCurve.Affine.addX, W, zero_mul, add_zero, sub_zero]
    field_simp [hZ, h2, hY, h2Y]
    ring
  have hy_eq : (Y'n : ZMod p) / (Z'n : ZMod p) ^ 3 =
      W.addY (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3)) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, W, zero_mul, sub_zero]
    rw [← hx_eq, hslope, hY', hX', hZ']
    field_simp [hZ, h2, hY, h2Y]
    ring
  have hEq' : (Y'n : ZMod p) ^ 2 = (X'n : ZMod p) ^ 3 + A * (X'n : ZMod p) * (Z'n : ZMod p) ^ 4 +
      B * (Z'n : ZMod p) ^ 6 := by
    have hns := WeierstrassCurve.Affine.nonsingular_add hPns hPns (fun hxy => hy_ne hxy.2)
    have hweq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff, ← hx_eq, ← hy_eq] at hweq
    simp only [W, zero_mul, add_zero] at hweq
    field_simp [hZ'0] at hweq
    linear_combination hweq
  have hP' : JacOn (A_n : ZMod p) (B_n : ZMod p) (ecDouble P A_n N).1 := ⟨hZ'0, hEq'⟩
  refine ⟨hP', ?_⟩
  rw [show jacToPt h2 hdisc P hP + jacToPt h2 hdisc P hP =
      WeierstrassCurve.Affine.Point.some (X / Z ^ 2) (Y / Z ^ 3) hPns +
      WeierstrassCurve.Affine.Point.some (X / Z ^ 2) (Y / Z ^ 3) hPns from rfl]
  rw [hadd]
  unfold jacToPt
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma ecAdd_sound {p N A_n B_n : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 0 < N)
    (h2 : (2 : ZMod p) ≠ 0)
    (hdisc : 4 * (A_n : ZMod p) ^ 3 + 27 * (B_n : ZMod p) ^ 2 ≠ 0)
    (P1 P2 : ℕ × ℕ × ℕ) (hP1 : JacOn (A_n : ZMod p) (B_n : ZMod p) P1)
    (hP2 : JacOn (A_n : ZMod p) (B_n : ZMod p) P2)
    (hd : ((ecAdd P1 P2 N).2 : ZMod p) ≠ 0) :
    ∃ hP3 : JacOn (A_n : ZMod p) (B_n : ZMod p) (ecAdd P1 P2 N).1,
      jacToPt h2 hdisc (ecAdd P1 P2 N).1 hP3 =
        jacToPt h2 hdisc P1 hP1 + jacToPt h2 hdisc P2 hP2 := by
  let A : ZMod p := A_n
  let B : ZMod p := B_n
  let X1 : ZMod p := P1.1; let Y1 : ZMod p := P1.2.1; let Z1 : ZMod p := P1.2.2
  let X2 : ZMod p := P2.1; let Y2 : ZMod p := P2.2.1; let Z2 : ZMod p := P2.2.2
  have hZ1 : Z1 ≠ 0 := hP1.1
  have hZ2 : Z2 ≠ 0 := hP2.1
  set Z1_2n := (P1.2.2 * P1.2.2) % N
  set Z2_2n := (P2.2.2 * P2.2.2) % N
  set U1n := (P1.1 * Z2_2n) % N
  set U2n := (P2.1 * Z1_2n) % N
  set S1n := (P1.2.1 * Z2_2n % N * P2.2.2) % N
  set S2n := (P2.2.1 * Z1_2n % N * P1.2.2) % N
  set Hn := (U2n + N - U1n) % N
  set Rn := (S2n + N - S1n) % N
  set H2n := (Hn * Hn) % N
  set H3n := (H2n * Hn) % N
  set U1H2n := (U1n * H2n) % N
  set X3n := (Rn * Rn + 3 * N - H3n - 2 * U1H2n) % N
  set Y3n := (Rn * (U1H2n + N - X3n) + N * N - S1n * H3n) % N
  set Z3n := (Hn * P1.2.2 % N * P2.2.2) % N
  have hU1_lt : U1n < N := Nat.mod_lt _ hN
  have hS1_lt : S1n < N := Nat.mod_lt _ hN
  have hH3_lt : H3n < N := Nat.mod_lt _ hN
  have hU1H2_lt : U1H2n < N := Nat.mod_lt _ hN
  have hX3_lt : X3n < N := Nat.mod_lt _ hN
  have hZ1_2 : (Z1_2n : ZMod p) = Z1 ^ 2 := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hZ2_2 : (Z2_2n : ZMod p) = Z2 ^ 2 := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hU1 : (U1n : ZMod p) = X1 * Z2 ^ 2 := by rw [zmod_cast_mod hpN, Nat.cast_mul, hZ2_2]
  have hU2 : (U2n : ZMod p) = X2 * Z1 ^ 2 := by rw [zmod_cast_mod hpN, Nat.cast_mul, hZ1_2]
  have hS1 : (S1n : ZMod p) = Y1 * Z2 ^ 3 := by
    rw [zmod_cast_mod hpN, Nat.cast_mul, zmod_cast_mod hpN, Nat.cast_mul, hZ2_2]; ring
  have hS2 : (S2n : ZMod p) = Y2 * Z1 ^ 3 := by
    rw [zmod_cast_mod hpN, Nat.cast_mul, zmod_cast_mod hpN, Nat.cast_mul, hZ1_2]; ring
  have hH : (Hn : ZMod p) = X2 * Z1 ^ 2 - X1 * Z2 ^ 2 := by
    have hle : U1n ≤ U2n + 1 * N := by omega
    simpa only [one_mul, hU2, hU1] using zmod_cast_sub_mod hpN hle
  have hR : (Rn : ZMod p) = Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3 := by
    have hle : S1n ≤ S2n + 1 * N := by omega
    simpa only [one_mul, hS2, hS1] using zmod_cast_sub_mod hpN hle
  have hH0 : (Hn : ZMod p) ≠ 0 := hd
  have hH2 : (H2n : ZMod p) = (Hn : ZMod p) ^ 2 := by rw [zmod_cast_mod hpN]; push_cast; ring
  have hH3 : (H3n : ZMod p) = (Hn : ZMod p) ^ 3 := by rw [zmod_cast_mod hpN, Nat.cast_mul, hH2]; ring
  have hU1H2 : (U1H2n : ZMod p) = (U1n : ZMod p) * (Hn : ZMod p) ^ 2 := by
    rw [zmod_cast_mod hpN, Nat.cast_mul, hH2]
  have hX3 : (X3n : ZMod p) = (Rn : ZMod p) ^ 2 - (Hn : ZMod p) ^ 3 - 2 * ((U1n : ZMod p) * (Hn : ZMod p) ^ 2) := by
    have hle1 : H3n + 2 * U1H2n ≤ Rn * Rn + 3 * N := by omega
    have hsub_eq : Rn * Rn + 3 * N - H3n - 2 * U1H2n = Rn * Rn + 3 * N - (H3n + 2 * U1H2n) := by omega
    rw [show X3n = (Rn * Rn + 3 * N - (H3n + 2 * U1H2n)) % N by rw [← hsub_eq]]
    rw [zmod_cast_sub_mod hpN hle1]; push_cast; rw [hH3, hU1H2]; ring
  have hY3 : (Y3n : ZMod p) = (Rn : ZMod p) * ((U1n : ZMod p) * (Hn : ZMod p) ^ 2 - (X3n : ZMod p)) -
      (S1n : ZMod p) * (Hn : ZMod p) ^ 3 := by
    have hle1 : X3n ≤ U1H2n + N := by omega
    have hle2 : S1n * H3n ≤ Rn * (U1H2n + N - X3n) + N * N := by
      have : S1n * H3n < N * N := Nat.mul_lt_mul'' hS1_lt hH3_lt
      omega
    rw [zmod_cast_sub_mod hpN hle2]
    push_cast
    rw [Nat.cast_sub hle1, Nat.cast_add, (ZMod.natCast_eq_zero_iff N p).mpr hpN, add_zero, hU1H2, hH3]
  have hZ3 : (Z3n : ZMod p) = (Hn : ZMod p) * Z1 * Z2 := by
    rw [zmod_cast_mod hpN, Nat.cast_mul, zmod_cast_mod hpN, Nat.cast_mul]
  have hZ30 : (Z3n : ZMod p) ≠ 0 := by rw [hZ3]; exact mul_ne_zero (mul_ne_zero hH0 hZ1) hZ2
  let W : WeierstrassCurve.Affine (ZMod p) := shortW A B
  have hx_ne : X1 / Z1 ^ 2 ≠ X2 / Z2 ^ 2 := by
    intro h
    apply hH0
    rw [hH]
    field_simp [hZ1, hZ2] at h
    linear_combination -h
  have h1ns : W.Nonsingular (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) := short_nonsingular h2 hdisc (by
    rw [WeierstrassCurve.Affine.equation_iff]; simp only [W, shortW, zero_mul, add_zero]
    field_simp [hZ1]; linear_combination hP1.2)
  have h2ns : W.Nonsingular (X2 / Z2 ^ 2) (Y2 / Z2 ^ 3) := short_nonsingular h2 hdisc (by
    rw [WeierstrassCurve.Affine.equation_iff]; simp only [W, shortW, zero_mul, add_zero]
    field_simp [hZ2]; linear_combination hP2.2)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (W := W) (h₁ := h1ns) (h₂ := h2ns) hx_ne
  have hslope : W.slope (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (Y2 / Z2 ^ 3) =
      (Rn : ZMod p) / ((Hn : ZMod p) * Z1 * Z2) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    have hden1 : X1 / Z1 ^ 2 - X2 / Z2 ^ 2 ≠ 0 := sub_ne_zero.mpr hx_ne
    have hden2 : (Hn : ZMod p) * Z1 * Z2 ≠ 0 := mul_ne_zero (mul_ne_zero hH0 hZ1) hZ2
    rw [div_eq_div_iff hden1 hden2, hR, hH]
    field_simp [hZ1, hZ2]
    ring
  have hx_eq : (X3n : ZMod p) / (Z3n : ZMod p) ^ 2 =
      W.addX (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (W.slope (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (Y2 / Z2 ^ 3)) := by
    rw [hslope, hX3, hZ3, hU1]
    simp only [WeierstrassCurve.Affine.addX, W, zero_mul, add_zero, sub_zero]
    field_simp [hZ1, hZ2, hH0]
    rw [hH]; ring
  have hy_eq : (Y3n : ZMod p) / (Z3n : ZMod p) ^ 3 =
      W.addY (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (W.slope (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (Y2 / Z2 ^ 3)) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, W, zero_mul, sub_zero]
    rw [← hx_eq, hslope, hY3, hZ3, hU1, hS1]
    field_simp [hZ1, hZ2, hH0]
    ring
  have hEq3 : (Y3n : ZMod p) ^ 2 = (X3n : ZMod p) ^ 3 + A * (X3n : ZMod p) * (Z3n : ZMod p) ^ 4 +
      B * (Z3n : ZMod p) ^ 6 := by
    have hns := WeierstrassCurve.Affine.nonsingular_add h1ns h2ns (fun hxy => hx_ne hxy.1)
    have hweq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff, ← hx_eq, ← hy_eq] at hweq
    simp only [W, zero_mul, add_zero] at hweq
    field_simp [hZ30] at hweq
    linear_combination hweq
  have hP3 : JacOn (A_n : ZMod p) (B_n : ZMod p) (ecAdd P1 P2 N).1 := ⟨hZ30, hEq3⟩
  refine ⟨hP3, ?_⟩
  rw [show jacToPt h2 hdisc P1 hP1 + jacToPt h2 hdisc P2 hP2 =
      WeierstrassCurve.Affine.Point.some (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) h1ns +
      WeierstrassCurve.Affine.Point.some (X2 / Z2 ^ 2) (Y2 / Z2 ^ 3) h2ns from rfl]
  rw [hadd]
  unfold jacToPt
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma ecMulFuel_sound {p N A_n B_n : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 0 < N)
    (h2 : (2 : ZMod p) ≠ 0)
    (hdisc : 4 * (A_n : ZMod p) ^ 3 + 27 * (B_n : ZMod p) ^ 2 ≠ 0)
    (P : ℕ × ℕ × ℕ) (hP : JacOn (A_n : ZMod p) (B_n : ZMod p) P) :
    ∀ (f k : ℕ), 1 ≤ k → k < 2 ^ (f + 1) →
      ((ecMulFuel f k P A_n N).2 : ZMod p) ≠ 0 →
      ∃ hR : JacOn (A_n : ZMod p) (B_n : ZMod p) (ecMulFuel f k P A_n N).1,
        jacToPt h2 hdisc (ecMulFuel f k P A_n N).1 hR = k • jacToPt h2 hdisc P hP
  | 0, k, hk1, hklt, _ => by
    have hk : k = 1 := by omega
    subst hk
    exact ⟨hP, by simp [ecMulFuel]⟩
  | f + 1, k, hk1, hklt, hG => by
    unfold ecMulFuel at hG ⊢
    by_cases hk_le : k ≤ 1
    · have hk : k = 1 := by omega
      subst hk
      simp only [hk_le, ↓reduceIte]
      exact ⟨hP, by simp⟩
    · simp only [hk_le, ↓reduceIte] at hG ⊢
      have hhalf1 : 1 ≤ k / 2 := by omega
      have hhalflt : k / 2 < 2 ^ (f + 1) := by rw [Nat.pow_succ] at hklt; omega
      by_cases hpar : k % 2 = 0
      · simp only [hpar, ↓reduceIte] at hG ⊢
        obtain ⟨hG_r, hG_d⟩ := zmod_mul_ne_zero_left hpN hG
        obtain ⟨hrOn, hrEq⟩ := ecMulFuel_sound hpN hN h2 hdisc P hP f (k / 2) hhalf1 hhalflt hG_r
        obtain ⟨hdOn, hdEq⟩ := ecDouble_sound hpN hN h2 hdisc _ hrOn hG_d
        refine ⟨hdOn, ?_⟩
        rw [hdEq, hrEq, ← two_nsmul, ← mul_nsmul', show 2 * (k / 2) = k by omega]
      · simp only [hpar, ↓reduceIte] at hG ⊢
        obtain ⟨hG_g1, hG_a⟩ := zmod_mul_ne_zero_left hpN hG
        obtain ⟨hG_r, hG_d⟩ := zmod_mul_ne_zero_left hpN hG_g1
        obtain ⟨hrOn, hrEq⟩ := ecMulFuel_sound hpN hN h2 hdisc P hP f (k / 2) hhalf1 hhalflt hG_r
        obtain ⟨hdOn, hdEq⟩ := ecDouble_sound hpN hN h2 hdisc _ hrOn hG_d
        obtain ⟨haOn, haEq⟩ := ecAdd_sound hpN hN h2 hdisc _ P hdOn hP hG_a
        refine ⟨haOn, ?_⟩
        rw [haEq, hdEq, hrEq, ← two_nsmul, ← mul_nsmul', ← succ_nsmul, show 2 * (k / 2) + 1 = k by omega]

lemma checkECPP_sound {N A B k q Px Py : ℕ}
    (hchk : checkECPP N A B k q Px Py = true) (hq : q.Prime) : N.Prime := by
  simp only [checkECPP, checkECPP2, checkECPP3, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN3, h6⟩, hdiscN⟩, hon⟩, hq5⟩, hqbig⟩, hk1⟩, hklt⟩, hqlt⟩, ⟨⟨hG1, hZQ⟩, ⟨hG2, hneg⟩⟩⟩
  have hNpos : 0 < N := by omega
  rw [B350_eq] at hklt hqlt
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun d hd2 hdsq hdN => ?_⟩
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := (Nat.minFac_dvd d).trans hdN
  have hpd : p ≤ d := Nat.minFac_le (by omega)
  have hp2 : p * p ≤ N := (Nat.mul_le_mul hpd hpd).trans ((Nat.mul_le_mul hdsq hdsq).trans (Nat.sqrt_le N))
  have : Fact p.Prime := ⟨hp⟩
  have h6p : (6 : ZMod p) ≠ 0 := zmod_ne_zero_of_gcd_one hp hpN h6
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h2; apply h6p
    rw [show (6 : ZMod p) = 2 * 3 by norm_num, h2, zero_mul]
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with hp2' | ho
    · exfalso; apply h2p
      have : ((2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [hp2'])
      simpa using this
    · exact ho
  have hdisc_p : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 := by
    have h1 := zmod_ne_zero_of_gcd_one hp hpN hdiscN
    rw [zmod_cast_mod hpN] at h1
    push_cast at h1
    convert h1 using 1; ring
  have hP0 : JacOn (A : ZMod p) (B : ZMod p) (Px % N, Py % N, 1) := by
    refine ⟨by simp, ?_⟩
    have h1 := congrArg (Nat.cast (R := ZMod p)) hon
    rw [zmod_cast_mod hpN, zmod_cast_mod hpN] at h1
    simp only [Nat.cast_one, one_pow, mul_one, zmod_cast_mod hpN]
    push_cast at h1 ⊢
    linear_combination h1
  have hG1p : ((ecMulFuel 350 k (Px % N, Py % N, 1) A N).2 : ZMod p) ≠ 0 :=
    zmod_ne_zero_of_gcd_one hp hpN hG1
  have hklt' : k < 2 ^ (350 + 1) := lt_of_lt_of_le hklt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hQon, _⟩ := ecMulFuel_sound hpN hNpos h2p hdisc_p _ hP0 350 k hk1 hklt' hG1p
  set Q := (ecMulFuel 350 k (Px % N, Py % N, 1) A N).1
  have hG2p : ((ecMulFuel 350 (q - 1) Q A N).2 : ZMod p) ≠ 0 :=
    zmod_ne_zero_of_gcd_one hp hpN hG2
  have hqlt' : q - 1 < 2 ^ (350 + 1) :=
    lt_of_lt_of_le (show q - 1 < 2 ^ 350 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hRon, hReq⟩ := ecMulFuel_sound hpN hNpos h2p hdisc_p Q hQon 350 (q - 1) (by omega) hqlt' hG2p
  set R := (ecMulFuel 350 (q - 1) Q A N).1
  simp only [isNegJac, Bool.and_eq_true, decide_eq_true_eq] at hneg
  obtain ⟨hnegX, hnegY⟩ := hneg
  have hR_neg : jacToPt h2p hdisc_p R hRon = - jacToPt h2p hdisc_p Q hQon := by
    unfold jacToPt
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, shortW, zero_mul, sub_zero]
    have hZR : (R.2.2 : ZMod p) ≠ 0 := hRon.1
    have hZQ' : (Q.2.2 : ZMod p) ≠ 0 := hQon.1
    have hxC : (R.1 : ZMod p) * (Q.2.2 : ZMod p) ^ 2 = (Q.1 : ZMod p) * (R.2.2 : ZMod p) ^ 2 := by
      have h1 := congrArg (Nat.cast (R := ZMod p)) hnegX
      rw [zmod_cast_mod hpN, zmod_cast_mod hpN] at h1
      push_cast at h1
      rw [zmod_cast_mod hpN, zmod_cast_mod hpN] at h1
      push_cast at h1
      linear_combination h1
    have hyC : (R.2.1 : ZMod p) * (Q.2.2 : ZMod p) ^ 3 + (Q.2.1 : ZMod p) * (R.2.2 : ZMod p) ^ 3 = 0 := by
      have h1 := congrArg (Nat.cast (R := ZMod p)) hnegY
      rw [zmod_cast_mod hpN] at h1
      push_cast at h1
      rw [zmod_cast_mod hpN, zmod_cast_mod hpN] at h1
      push_cast at h1
      rw [zmod_cast_mod hpN, zmod_cast_mod hpN] at h1
      push_cast at h1
      linear_combination h1
    constructor
    · field_simp [hZR, hZQ']; linear_combination hxC
    · field_simp [hZR, hZQ']; linear_combination hyC
  set ptQ := jacToPt h2p hdisc_p Q hQon
  have hq_smul : q • ptQ = 0 := by
    rw [show q = (q - 1) + 1 by omega, succ_nsmul, ← hReq, hR_neg, neg_add_cancel]
  have hptQ_ne : ptQ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hord_eq : addOrderOf ptQ = q := by
    have hdvd : addOrderOf ptQ ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hq_smul
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hEq
    · exfalso
      have h0 := addOrderOf_nsmul_eq_zero ptQ
      rw [h1, one_nsmul] at h0
      exact hptQ_ne h0
    · exact hEq
  obtain ⟨instFin, hcard_le⟩ := short_card_le hp hp_odd (A : ZMod p) (B : ZMod p)
  have hcard_pos : 0 < Fintype.card (shortW (A : ZMod p) (B : ZMod p)).Point :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_le_card : q ≤ Fintype.card (shortW (A : ZMod p) (B : ZMod p)).Point := by
    rw [← hord_eq]
    exact Nat.le_of_dvd hcard_pos (addOrderOf_dvd_card (x := ptQ))
  have hq1_le : q - 1 ≤ 2 * p := by omega
  have hsq_le : (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1_le hq1_le
  have h4p2 : (2 * p) * (2 * p) = 4 * (p * p) := by ring
  omega

-- 6. Greedy step certification for OEIS A364456

def checkEarlierAux (L : List ℕ) (P p : ℕ) : Bool :=
  (List.range p).all (fun q => checkComp q || decide (q ∈ L) || checkComp (P - q))

lemma next_eq_of_cert {L : List ℕ} {p : ℕ}
    (hp : p.Prime)
    (hnotmem : p ∉ L)
    (hdiff : (L.prod - p).Prime)
    (hmin : checkEarlierAux L L.prod p = true) :
    OMA.S_oeis_a364456.next L = p := by
  unfold OMA.S_oeis_a364456.next
  apply IsLeast.csInf_eq
  refine ⟨⟨hp, hnotmem, hdiff⟩, fun q hq => ?_⟩
  rcases hq with ⟨hqp, hqnm, hqdiff⟩
  by_contra hlt
  have hqlt : q < p := Nat.lt_of_not_ge hlt
  have hmem : q ∈ List.range p := List.mem_range.mpr hqlt
  simp only [checkEarlierAux, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmin
  rcases hmin q hmem with (hcompq | hqL) | hcompdiff
  · exact checkComp_sound hcompq hqp
  · exact hqnm hqL
  · exact checkComp_sound hcompdiff hqdiff

lemma terms_prefix_getD {k i : ℕ} (hi : i < (OMA.S_oeis_a364456.terms k).length) :
    ∀ m : ℕ, k ≤ m → (OMA.S_oeis_a364456.terms m).getD i 0 = (OMA.S_oeis_a364456.terms k).getD i 0 := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hlen : (OMA.S_oeis_a364456.terms k).length ≤ (OMA.S_oeis_a364456.terms m).length := by
      clear ih hi
      induction m, hkm using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih2 =>
        rw [OMA.S_oeis_a364456.terms, List.length_append, List.length_singleton]
        omega
    rw [OMA.S_oeis_a364456.terms, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
    exact ih

-- 7. Certified prime DAG (497 unique primes, topologically sorted)
private lemma pr_0 : Nat.Prime 2 := isPrimeBase_sound (by decide +kernel)
private lemma pr_1 : Nat.Prime 3 := isPrimeBase_sound (by decide +kernel)
private lemma pr_2 : Nat.Prime 5 := isPrimeBase_sound (by decide +kernel)
private lemma pr_3 : Nat.Prime 7 := isPrimeBase_sound (by decide +kernel)
private lemma pr_4 : Nat.Prime 11 := isPrimeBase_sound (by decide +kernel)
private lemma pr_5 : Nat.Prime 13 := isPrimeBase_sound (by decide +kernel)
private lemma pr_6 : Nat.Prime 17 := isPrimeBase_sound (by decide +kernel)
private lemma pr_7 : Nat.Prime 19 := isPrimeBase_sound (by decide +kernel)
private lemma pr_8 : Nat.Prime 23 := isPrimeBase_sound (by decide +kernel)
private lemma pr_9 : Nat.Prime 29 := isPrimeBase_sound (by decide +kernel)
private lemma pr_10 : Nat.Prime 31 := isPrimeBase_sound (by decide +kernel)
private lemma pr_11 : Nat.Prime 37 := isPrimeBase_sound (by decide +kernel)
private lemma pr_12 : Nat.Prime 41 := isPrimeBase_sound (by decide +kernel)
private lemma pr_13 : Nat.Prime 43 := isPrimeBase_sound (by decide +kernel)
private lemma pr_14 : Nat.Prime 47 := isPrimeBase_sound (by decide +kernel)
private lemma pr_15 : Nat.Prime 53 := isPrimeBase_sound (by decide +kernel)
private lemma pr_16 : Nat.Prime 61 := isPrimeBase_sound (by decide +kernel)
private lemma pr_17 : Nat.Prime 67 := isPrimeBase_sound (by decide +kernel)
private lemma pr_18 : Nat.Prime 71 := isPrimeBase_sound (by decide +kernel)
private lemma pr_19 : Nat.Prime 73 := isPrimeBase_sound (by decide +kernel)
private lemma pr_20 : Nat.Prime 79 := isPrimeBase_sound (by decide +kernel)
private lemma pr_21 : Nat.Prime 83 := isPrimeBase_sound (by decide +kernel)
private lemma pr_22 : Nat.Prime 103 := isPrimeBase_sound (by decide +kernel)
private lemma pr_23 : Nat.Prime 107 := isPrimeBase_sound (by decide +kernel)
private lemma pr_24 : Nat.Prime 109 := isPrimeBase_sound (by decide +kernel)
private lemma pr_25 : Nat.Prime 113 := isPrimeBase_sound (by decide +kernel)
private lemma pr_26 : Nat.Prime 139 := isPrimeBase_sound (by decide +kernel)
private lemma pr_27 : Nat.Prime 163 := isPrimeBase_sound (by decide +kernel)
private lemma pr_28 : Nat.Prime 181 := isPrimeBase_sound (by decide +kernel)
private lemma pr_29 : Nat.Prime 191 := isPrimeBase_sound (by decide +kernel)
private lemma pr_30 : Nat.Prime 193 := isPrimeBase_sound (by decide +kernel)
private lemma pr_31 : Nat.Prime 197 := isPrimeBase_sound (by decide +kernel)
private lemma pr_32 : Nat.Prime 199 := isPrimeBase_sound (by decide +kernel)
private lemma pr_33 : Nat.Prime 227 := isPrimeBase_sound (by decide +kernel)
private lemma pr_34 : Nat.Prime 229 := isPrimeBase_sound (by decide +kernel)
private lemma pr_35 : Nat.Prime 269 := isPrimeBase_sound (by decide +kernel)
private lemma pr_36 : Nat.Prime 281 := isPrimeBase_sound (by decide +kernel)
private lemma pr_37 : Nat.Prime 283 := isPrimeBase_sound (by decide +kernel)
private lemma pr_38 : Nat.Prime 347 := isPrimeBase_sound (by decide +kernel)
private lemma pr_39 : Nat.Prime 379 := isPrimeBase_sound (by decide +kernel)
private lemma pr_40 : Nat.Prime 397 := isPrimeBase_sound (by decide +kernel)
private lemma pr_41 : Nat.Prime 401 := isPrimeBase_sound (by decide +kernel)
private lemma pr_42 : Nat.Prime 431 := isPrimeBase_sound (by decide +kernel)
private lemma pr_43 : Nat.Prime 439 := isPrimeBase_sound (by decide +kernel)
private lemma pr_44 : Nat.Prime 449 := isPrimeBase_sound (by decide +kernel)
private lemma pr_45 : Nat.Prime 467 := isPrimeBase_sound (by decide +kernel)
private lemma pr_46 : Nat.Prime 487 := isPrimeBase_sound (by decide +kernel)
private lemma pr_47 : Nat.Prime 503 := isPrimeBase_sound (by decide +kernel)
private lemma pr_48 : Nat.Prime 521 := isPrimeBase_sound (by decide +kernel)
private lemma pr_49 : Nat.Prime 569 := isPrimeBase_sound (by decide +kernel)
private lemma pr_50 : Nat.Prime 577 := isPrimeBase_sound (by decide +kernel)
private lemma pr_51 : Nat.Prime 601 := isPrimeBase_sound (by decide +kernel)
private lemma pr_52 : Nat.Prime 607 := isPrimeBase_sound (by decide +kernel)
private lemma pr_53 : Nat.Prime 617 := isPrimeBase_sound (by decide +kernel)
private lemma pr_54 : Nat.Prime 647 := isPrimeBase_sound (by decide +kernel)
private lemma pr_55 : Nat.Prime 691 := isPrimeBase_sound (by decide +kernel)
private lemma pr_56 : Nat.Prime 821 := isPrimeBase_sound (by decide +kernel)
private lemma pr_57 : Nat.Prime 829 := isPrimeBase_sound (by decide +kernel)
private lemma pr_58 : Nat.Prime 881 := isPrimeBase_sound (by decide +kernel)
private lemma pr_59 : Nat.Prime 971 := isPrimeBase_sound (by decide +kernel)
private lemma pr_60 : Nat.Prime 1019 := isPrimeBase_sound (by decide +kernel)
private lemma pr_61 : Nat.Prime 1039 := isPrimeBase_sound (by decide +kernel)
private lemma pr_62 : Nat.Prime 1153 := isPrimeBase_sound (by decide +kernel)
private lemma pr_63 : Nat.Prime 1171 := isPrimeBase_sound (by decide +kernel)
private lemma pr_64 : Nat.Prime 1223 := isPrimeBase_sound (by decide +kernel)
private lemma pr_65 : Nat.Prime 1283 := isPrimeBase_sound (by decide +kernel)
private lemma pr_66 : Nat.Prime 1291 := isPrimeBase_sound (by decide +kernel)
private lemma pr_67 : Nat.Prime 1429 := isPrimeBase_sound (by decide +kernel)
private lemma pr_68 : Nat.Prime 1531 := isPrimeBase_sound (by decide +kernel)
private lemma pr_69 : Nat.Prime 1571 := isPrimeBase_sound (by decide +kernel)
private lemma pr_70 : Nat.Prime 1697 := isPrimeBase_sound (by decide +kernel)
private lemma pr_71 : Nat.Prime 1733 := isPrimeBase_sound (by decide +kernel)
private lemma pr_72 : Nat.Prime 1867 := isPrimeBase_sound (by decide +kernel)
private lemma pr_73 : Nat.Prime 1879 := isPrimeBase_sound (by decide +kernel)
private lemma pr_74 : Nat.Prime 2297 := isPrimeBase_sound (by decide +kernel)
private lemma pr_75 : Nat.Prime 2543 := isPrimeBase_sound (by decide +kernel)
private lemma pr_76 : Nat.Prime 2609 := isPrimeBase_sound (by decide +kernel)
private lemma pr_77 : Nat.Prime 2711 := isPrimeBase_sound (by decide +kernel)
private lemma pr_78 : Nat.Prime 2927 := isPrimeBase_sound (by decide +kernel)
private lemma pr_79 : Nat.Prime 3209 := isPrimeBase_sound (by decide +kernel)
private lemma pr_80 : Nat.Prime 3307 := isPrimeBase_sound (by decide +kernel)
private lemma pr_81 : Nat.Prime 3347 := isPrimeBase_sound (by decide +kernel)
private lemma pr_82 : Nat.Prime 3593 := isPrimeBase_sound (by decide +kernel)
private lemma pr_83 : Nat.Prime 3617 := isPrimeBase_sound (by decide +kernel)
private lemma pr_84 : Nat.Prime 4657 := isPrimeBase_sound (by decide +kernel)
private lemma pr_85 : Nat.Prime 5059 := isPrimeBase_sound (by decide +kernel)
private lemma pr_86 : Nat.Prime 5521 := isPrimeBase_sound (by decide +kernel)
private lemma pr_87 : Nat.Prime 5839 := isPrimeBase_sound (by decide +kernel)
private lemma pr_88 : Nat.Prime 6079 := isPrimeBase_sound (by decide +kernel)
private lemma pr_89 : Nat.Prime 6917 := isPrimeBase_sound (by decide +kernel)
private lemma pr_90 : Nat.Prime 7369 := isPrimeBase_sound (by decide +kernel)
private lemma pr_91 : Nat.Prime 7489 := isPrimeBase_sound (by decide +kernel)
private lemma pr_92 : Nat.Prime 8101 := isPrimeBase_sound (by decide +kernel)
private lemma pr_93 : Nat.Prime 8123 := isPrimeBase_sound (by decide +kernel)
private lemma pr_94 : Nat.Prime 8443 := isPrimeBase_sound (by decide +kernel)
private lemma pr_95 : Nat.Prime 9011 := isPrimeBase_sound (by decide +kernel)
private lemma pr_96 : Nat.Prime 9649 := isPrimeBase_sound (by decide +kernel)
private lemma pr_97 : Nat.Prime 9833 := isPrimeBase_sound (by decide +kernel)
private lemma pr_98 : Nat.Prime 10831 := isPrimeBase_sound (by decide +kernel)
private lemma pr_99 : Nat.Prime 12113 := isPrimeBase_sound (by decide +kernel)
private lemma pr_100 : Nat.Prime 13241 := isPrimeBase_sound (by decide +kernel)
private lemma pr_101 : Nat.Prime 14867 := isPrimeBase_sound (by decide +kernel)
private lemma pr_102 : Nat.Prime 16561 := isPrimeBase_sound (by decide +kernel)
private lemma pr_103 : Nat.Prime 16889 := isPrimeBase_sound (by decide +kernel)
private lemma pr_104 : Nat.Prime 21587 := isPrimeBase_sound (by decide +kernel)
private lemma pr_105 : Nat.Prime 25609 := isPrimeBase_sound (by decide +kernel)
private lemma pr_106 : Nat.Prime 30013 := isPrimeBase_sound (by decide +kernel)
private lemma pr_107 : Nat.Prime 33547 := isPrimeBase_sound (by decide +kernel)
private lemma pr_108 : Nat.Prime 37397 := isPrimeBase_sound (by decide +kernel)
private lemma pr_109 : Nat.Prime 45317 := isPrimeBase_sound (by decide +kernel)
private lemma pr_110 : Nat.Prime 56099 := isPrimeBase_sound (by decide +kernel)
private lemma pr_111 : Nat.Prime 57143 := isPrimeBase_sound (by decide +kernel)
private lemma pr_112 : Nat.Prime 72073 := isPrimeBase_sound (by decide +kernel)
private lemma pr_113 : Nat.Prime 76913 := isPrimeBase_sound (by decide +kernel)
private lemma pr_114 : Nat.Prime 80231 := isPrimeBase_sound (by decide +kernel)
private lemma pr_115 : Nat.Prime 85363 := isPrimeBase_sound (by decide +kernel)
private lemma pr_116 : Nat.Prime 89329 := isPrimeBase_sound (by decide +kernel)
private lemma pr_117 : Nat.Prime 99191 := isPrimeBase_sound (by decide +kernel)
private lemma pr_118 : Nat.Prime 137659 := isPrimeBase_sound (by decide +kernel)
private lemma pr_119 : Nat.Prime 140779 := isPrimeBase_sound (by decide +kernel)
private lemma pr_120 : Nat.Prime 151289 := isPrimeBase_sound (by decide +kernel)
private lemma pr_121 : Nat.Prime 153913 := isPrimeBase_sound (by decide +kernel)
private lemma pr_122 : Nat.Prime 265403 := isPrimeBase_sound (by decide +kernel)
private lemma pr_123 : Nat.Prime 351691 := isPrimeBase_sound (by decide +kernel)
private lemma pr_124 : Nat.Prime 384001 := isPrimeBase_sound (by decide +kernel)
private lemma pr_125 : Nat.Prime 389891 := isPrimeBase_sound (by decide +kernel)
private lemma pr_126 : Nat.Prime 418909 := isPrimeBase_sound (by decide +kernel)
private lemma pr_127 : Nat.Prime 450361 := isPrimeBase_sound (by decide +kernel)
private lemma pr_128 : Nat.Prime 510481 := isPrimeBase_sound (by decide +kernel)
private lemma pr_129 : Nat.Prime 541529 := isPrimeBase_sound (by decide +kernel)
private lemma pr_130 : Nat.Prime 696743 := isPrimeBase_sound (by decide +kernel)
private lemma pr_131 : Nat.Prime 733123 := isPrimeBase_sound (by decide +kernel)
private lemma pr_132 : Nat.Prime 1376591 := checkPock_sound (a := 13) (F := 1376590) (qs := [2, 5, 137659]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_118, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_133 : Nat.Prime 1400107 := checkPock_sound (a := 3) (F := 1400106) (qs := [2, 3, 229, 1019]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_34, List.forall_mem_cons.mpr ⟨pr_60, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_134 : Nat.Prime 1427233 := checkPock_sound (a := 5) (F := 1427232) (qs := [2, 3, 14867]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_101, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_135 : Nat.Prime 1766899 := checkPock_sound (a := 2) (F := 1766898) (qs := [2, 3, 7, 37, 379]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_39, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_136 : Nat.Prime 1815703 := checkPock_sound (a := 3) (F := 1815702) (qs := [2, 3, 7, 17, 2543]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_75, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_137 : Nat.Prime 2282381 := checkPock_sound (a := 2) (F := 2282380) (qs := [2, 5, 139, 821]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_26, List.forall_mem_cons.mpr ⟨pr_56, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_138 : Nat.Prime 3590143 := checkPock_sound (a := 3) (F := 3590142) (qs := [2, 3, 29, 47, 439]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_9, List.forall_mem_cons.mpr ⟨pr_14, List.forall_mem_cons.mpr ⟨pr_43, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_139 : Nat.Prime 3897263 := checkPock_sound (a := 5) (F := 3897262) (qs := [2, 43, 45317]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_13, List.forall_mem_cons.mpr ⟨pr_109, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_140 : Nat.Prime 4087301 := checkPock_sound (a := 2) (F := 4087300) (qs := [2, 5, 7, 5839]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_87, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_141 : Nat.Prime 5492099 := checkPock_sound (a := 2) (F := 5492098) (qs := [2, 397, 6917]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_40, List.forall_mem_cons.mpr ⟨pr_89, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_142 : Nat.Prime 6912019 := checkPock_sound (a := 2) (F := 6912018) (qs := [2, 3, 384001]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_124, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_143 : Nat.Prime 14360573 := checkPock_sound (a := 2) (F := 14360572) (qs := [2, 3590143]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_138, fun _ h => nomatch h⟩⟩)
private lemma pr_144 : Nat.Prime 14804767 := checkPock_sound (a := 3) (F := 14804766) (qs := [2, 3, 281, 2927]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_36, List.forall_mem_cons.mpr ⟨pr_78, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_145 : Nat.Prime 21655091 := checkPock_sound (a := 6) (F := 21655090) (qs := [2, 5, 647, 3347]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_54, List.forall_mem_cons.mpr ⟨pr_81, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_146 : Nat.Prime 24485029 := checkPock_sound (a := 2) (F := 24485028) (qs := [2, 3, 617, 3307]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_53, List.forall_mem_cons.mpr ⟨pr_80, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_147 : Nat.Prime 34141669 := checkPock_sound (a := 10) (F := 34141668) (qs := [2, 3, 11, 181, 1429]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_28, List.forall_mem_cons.mpr ⟨pr_67, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_148 : Nat.Prime 53498941 := checkPock_sound (a := 2) (F := 53498940) (qs := [2, 3, 5, 11, 7369]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_90, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_149 : Nat.Prime 63842921 := checkPock_sound (a := 3) (F := 63842920) (qs := [2, 5, 29, 47, 1171]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_9, List.forall_mem_cons.mpr ⟨pr_14, List.forall_mem_cons.mpr ⟨pr_63, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_150 : Nat.Prime 66653429 := checkPock_sound (a := 2) (F := 66653428) (qs := [2, 37, 450361]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_127, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_151 : Nat.Prime 70952617 := checkPock_sound (a := 11) (F := 70952616) (qs := [2, 3, 7, 140779]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_119, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_152 : Nat.Prime 78399397 := checkPock_sound (a := 2) (F := 78399396) (qs := [2, 3, 19, 61, 1879]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_7, List.forall_mem_cons.mpr ⟨pr_16, List.forall_mem_cons.mpr ⟨pr_73, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_153 : Nat.Prime 128022409 := checkPock_sound (a := 13) (F := 128022408) (qs := [2, 3, 61, 103, 283]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_16, List.forall_mem_cons.mpr ⟨pr_22, List.forall_mem_cons.mpr ⟨pr_37, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_154 : Nat.Prime 129930547 := checkPock_sound (a := 2) (F := 129930546) (qs := [2, 3, 21655091]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_145, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_155 : Nat.Prime 164934613 := checkPock_sound (a := 5) (F := 164934612) (qs := [2, 3, 17, 83, 191]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_21, List.forall_mem_cons.mpr ⟨pr_29, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_156 : Nat.Prime 167298311 := checkPock_sound (a := 11) (F := 167298310) (qs := [2, 5, 163, 197, 521]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_27, List.forall_mem_cons.mpr ⟨pr_31, List.forall_mem_cons.mpr ⟨pr_48, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_157 : Nat.Prime 188468821 := checkPock_sound (a := 6) (F := 188468820) (qs := [2, 3, 5, 617, 1697]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_53, List.forall_mem_cons.mpr ⟨pr_70, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_158 : Nat.Prime 194324917 := checkPock_sound (a := 6) (F := 194324916) (qs := [2, 3, 1223, 13241]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_64, List.forall_mem_cons.mpr ⟨pr_100, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_159 : Nat.Prime 340510139 := checkPock_sound (a := 2) (F := 340510138) (qs := [2, 31, 5492099]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_10, List.forall_mem_cons.mpr ⟨pr_141, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_160 : Nat.Prime 533227433 := checkPock_sound (a := 3) (F := 533227432) (qs := [2, 66653429]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_150, fun _ h => nomatch h⟩⟩)
private lemma pr_161 : Nat.Prime 629059663 := checkPock_sound (a := 3) (F := 629059662) (qs := [2, 3, 7, 11, 151289]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_120, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_162 : Nat.Prime 687084467 := checkPock_sound (a := 2) (F := 687084466) (qs := [2, 71, 1039, 4657]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_18, List.forall_mem_cons.mpr ⟨pr_61, List.forall_mem_cons.mpr ⟨pr_84, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_163 : Nat.Prime 1040702797 := checkPock_sound (a := 2) (F := 1040702796) (qs := [2, 3, 7, 1376591]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_132, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_164 : Nat.Prime 1243498231 := checkPock_sound (a := 3) (F := 1243498230) (qs := [2, 3, 5, 13, 269, 439]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_35, List.forall_mem_cons.mpr ⟨pr_43, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_165 : Nat.Prime 1659915947 := checkPock_sound (a := 5) (F := 1659915946) (qs := [2, 13, 63842921]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_149, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_166 : Nat.Prime 1943249171 := checkPock_sound (a := 2) (F := 1943249170) (qs := [2, 5, 194324917]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_158, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_167 : Nat.Prime 2067489371 := checkPock_sound (a := 2) (F := 2067489370) (qs := [2, 5, 19, 41, 265403]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_7, List.forall_mem_cons.mpr ⟨pr_12, List.forall_mem_cons.mpr ⟨pr_122, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_168 : Nat.Prime 2165992093 := checkPock_sound (a := 2) (F := 2165992092) (qs := [2, 3, 11, 607, 9011]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_52, List.forall_mem_cons.mpr ⟨pr_95, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_169 : Nat.Prime 2324107133 := checkPock_sound (a := 2) (F := 2324107132) (qs := [2, 19, 73, 418909]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_7, List.forall_mem_cons.mpr ⟨pr_19, List.forall_mem_cons.mpr ⟨pr_126, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_170 : Nat.Prime 2890957081 := checkPock_sound (a := 14) (F := 2890957080) (qs := [2, 3, 5, 11, 31, 43, 53]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_10, List.forall_mem_cons.mpr ⟨pr_13, List.forall_mem_cons.mpr ⟨pr_15, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩)
private lemma pr_171 : Nat.Prime 3379929481 := checkPock_sound (a := 14) (F := 3379929480) (qs := [2, 3, 5, 61, 153913]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_16, List.forall_mem_cons.mpr ⟨pr_121, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_172 : Nat.Prime 10555815233 := checkPock_sound (a := 3) (F := 10555815232) (qs := [2, 164934613]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_155, fun _ h => nomatch h⟩⟩)
private lemma pr_173 : Nat.Prime 12700831753 := checkPock_sound (a := 10) (F := 12700831752) (qs := [2, 3, 7, 57143]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_111, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_174 : Nat.Prime 16875565747 := checkPock_sound (a := 3) (F := 16875565746) (qs := [2, 3, 13, 17, 1571, 8101]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_69, List.forall_mem_cons.mpr ⟨pr_92, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_175 : Nat.Prime 17864196143 := checkPock_sound (a := 10) (F := 17864196142) (qs := [2, 13, 687084467]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_162, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_176 : Nat.Prime 23650516369 := checkPock_sound (a := 11) (F := 23650516368) (qs := [2, 3, 467, 351691]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_45, List.forall_mem_cons.mpr ⟨pr_123, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_177 : Nat.Prime 38015337937 := checkPock_sound (a := 5) (F := 38015337936) (qs := [2, 3, 347, 2282381]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_38, List.forall_mem_cons.mpr ⟨pr_137, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_178 : Nat.Prime 57200918627 := checkPock_sound (a := 2) (F := 57200918626) (qs := [2, 23, 1243498231]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_8, List.forall_mem_cons.mpr ⟨pr_164, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_179 : Nat.Prime 75037901803 := checkPock_sound (a := 3) (F := 75037901802) (qs := [2, 3, 3209, 3897263]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_79, List.forall_mem_cons.mpr ⟨pr_139, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_180 : Nat.Prime 101253394483 := checkPock_sound (a := 3) (F := 101253394482) (qs := [2, 3, 16875565747]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_174, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_181 : Nat.Prime 196997430131 := checkPock_sound (a := 2) (F := 196997430130) (qs := [2, 5, 577, 34141669]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_50, List.forall_mem_cons.mpr ⟨pr_147, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_182 : Nat.Prime 223075345747 := checkPock_sound (a := 2) (F := 223075345746) (qs := [2, 3, 11, 3379929481]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_171, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_183 : Nat.Prime 390565164917 := checkPock_sound (a := 2) (F := 390565164916) (qs := [2, 37, 43, 1427233]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_13, List.forall_mem_cons.mpr ⟨pr_134, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_184 : Nat.Prime 568663041539 := checkPock_sound (a := 2) (F := 568663041538) (qs := [2, 269, 2711, 389891]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_35, List.forall_mem_cons.mpr ⟨pr_77, List.forall_mem_cons.mpr ⟨pr_125, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_185 : Nat.Prime 1029616535287 := checkPock_sound (a := 3) (F := 1029616535286) (qs := [2, 3, 57200918627]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_178, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_186 : Nat.Prime 1727313118409 := checkPock_sound (a := 3) (F := 1727313118408) (qs := [2, 17, 12700831753]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_173, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_187 : Nat.Prime 1735369251461 := checkPock_sound (a := 3) (F := 1735369251460) (qs := [2, 5, 13, 23, 3617, 80231]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_8, List.forall_mem_cons.mpr ⟨pr_83, List.forall_mem_cons.mpr ⟨pr_114, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_188 : Nat.Prime 2363969161573 := checkPock_sound (a := 2) (F := 2363969161572) (qs := [2, 3, 196997430131]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_181, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_189 : Nat.Prime 3454626236819 := checkPock_sound (a := 2) (F := 3454626236818) (qs := [2, 1727313118409]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_186, fun _ h => nomatch h⟩⟩)
private lemma pr_190 : Nat.Prime 4263146219701 := checkPock_sound (a := 2) (F := 4263146219700) (qs := [2, 3, 5, 37, 128022409]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_153, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_191 : Nat.Prime 9250815248413 := checkPock_sound (a := 5) (F := 9250815248412) (qs := [2, 3, 9833, 78399397]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_97, List.forall_mem_cons.mpr ⟨pr_152, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_192 : Nat.Prime 16281661651603 := checkPock_sound (a := 2) (F := 41472114) (qs := [2, 3, 6912019]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_142, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_193 : Nat.Prime 22478253575227 := checkPock_sound (a := 2) (F := 22478253575226) (qs := [2, 3, 37, 101253394483]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_180, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_194 : Nat.Prime 26025579740833 := checkPock_sound (a := 5) (F := 26025579740832) (qs := [2, 3, 7, 193, 2609, 76913]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_30, List.forall_mem_cons.mpr ⟨pr_76, List.forall_mem_cons.mpr ⟨pr_113, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_195 : Nat.Prime 28511257044229 := checkPock_sound (a := 2) (F := 28511257044228) (qs := [2, 3, 7, 19, 17864196143]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_7, List.forall_mem_cons.mpr ⟨pr_175, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_196 : Nat.Prime 30160669090969 := checkPock_sound (a := 11) (F := 30160669090968) (qs := [2, 3, 13, 6079, 1766899]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_88, List.forall_mem_cons.mpr ⟨pr_135, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_197 : Nat.Prime 32537533221047 := checkPock_sound (a := 5) (F := 32537533221046) (qs := [2, 7, 29, 37, 2165992093]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_9, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_168, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_198 : Nat.Prime 73614864096511 := checkPock_sound (a := 3) (F := 73614864096510) (qs := [2, 3, 5, 11, 223075345747]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_182, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_199 : Nat.Prime 319975060097569 := checkPock_sound (a := 11) (F := 319975060097568) (qs := [2, 3, 197, 691, 24485029]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_31, List.forall_mem_cons.mpr ⟨pr_55, List.forall_mem_cons.mpr ⟨pr_146, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_200 : Nat.Prime 325938214738289 := checkPock_sound (a := 3) (F := 325938214738288) (qs := [2, 401, 829, 5059, 12113]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_41, List.forall_mem_cons.mpr ⟨pr_57, List.forall_mem_cons.mpr ⟨pr_85, List.forall_mem_cons.mpr ⟨pr_99, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_201 : Nat.Prime 762645770672237 := checkPock_sound (a := 2) (F := 762645770672236) (qs := [2, 11, 1283, 9649, 1400107]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_65, List.forall_mem_cons.mpr ⟨pr_96, List.forall_mem_cons.mpr ⟨pr_133, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_202 : Nat.Prime 873581553666721 := checkPock_sound (a := 19) (F := 873581553666720) (qs := [2, 3, 5, 83, 113, 1153, 56099]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_21, List.forall_mem_cons.mpr ⟨pr_25, List.forall_mem_cons.mpr ⟨pr_62, List.forall_mem_cons.mpr ⟨pr_110, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩)
private lemma pr_203 : Nat.Prime 1168961538815051 := checkPock_sound (a := 2) (F := 1168961538815050) (qs := [2, 5, 53, 227, 1943249171]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_15, List.forall_mem_cons.mpr ⟨pr_33, List.forall_mem_cons.mpr ⟨pr_166, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_204 : Nat.Prime 1515561401277601 := checkPock_sound (a := 7) (F := 1515561401277600) (qs := [2, 3, 5, 43, 3593, 4087301]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_13, List.forall_mem_cons.mpr ⟨pr_82, List.forall_mem_cons.mpr ⟨pr_140, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_205 : Nat.Prime 2050763381988611 := checkPock_sound (a := 2) (F := 2050763381988610) (qs := [2, 5, 99191, 2067489371]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_117, List.forall_mem_cons.mpr ⟨pr_167, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_206 : Nat.Prime 4953442009411439 := checkPock_sound (a := 11) (F := 4953442009411438) (qs := [2, 31, 37, 43, 72073, 696743]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_10, List.forall_mem_cons.mpr ⟨pr_11, List.forall_mem_cons.mpr ⟨pr_13, List.forall_mem_cons.mpr ⟨pr_112, List.forall_mem_cons.mpr ⟨pr_130, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_207 : Nat.Prime 8648062349716453 := checkPock_sound (a := 5) (F := 20269165332) (qs := [2, 3, 13, 129930547]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_5, List.forall_mem_cons.mpr ⟨pr_154, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_208 : Nat.Prime 22210269237486271 := checkPock_sound (a := 3) (F := 22210269237486270) (qs := [2, 3, 5, 85363, 2890957081]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_115, List.forall_mem_cons.mpr ⟨pr_170, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_209 : Nat.Prime 203042742429914347 := checkPock_sound (a := 3) (F := 203042742429914346) (qs := [2, 3, 163, 89329, 2324107133]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_27, List.forall_mem_cons.mpr ⟨pr_116, List.forall_mem_cons.mpr ⟨pr_169, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_210 : Nat.Prime 337648891058430181 := checkPock_sound (a := 11) (F := 728475000180) (qs := [2, 3, 5, 16561, 733123]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_102, List.forall_mem_cons.mpr ⟨pr_131, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_211 : Nat.Prime 361996636892972801 := checkPock_sound (a := 13) (F := 91907667200) (qs := [2, 5, 14360573]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_143, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_212 : Nat.Prime 368975626726672981 := checkPock_sound (a := 10) (F := 368975626726672980) (qs := [2, 3, 5, 7, 32537533221047]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_197, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_213 : Nat.Prime 1289406373212080197 := checkPock_sound (a := 2) (F := 1289406373212080196) (qs := [2, 3, 41, 873581553666721]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_12, List.forall_mem_cons.mpr ⟨pr_202, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_214 : Nat.Prime 1310405885011693381 := checkPock_sound (a := 11) (F := 1310405885011693380) (qs := [2, 3, 5, 47, 109, 4263146219701]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_14, List.forall_mem_cons.mpr ⟨pr_24, List.forall_mem_cons.mpr ⟨pr_190, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_215 : Nat.Prime 1735955573760683167 := checkPock_sound (a := 6) (F := 3421862979582) (qs := [2, 3, 29, 10831, 1815703]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_9, List.forall_mem_cons.mpr ⟨pr_98, List.forall_mem_cons.mpr ⟨pr_136, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_216 : Nat.Prime 2789971406935155649 := checkPock_sound (a := 7) (F := 2789971406935155648) (qs := [2, 3, 19, 487, 503, 1040702797]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_7, List.forall_mem_cons.mpr ⟨pr_46, List.forall_mem_cons.mpr ⟨pr_47, List.forall_mem_cons.mpr ⟨pr_163, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_217 : Nat.Prime 2873669496544120721 := checkPock_sound (a := 3) (F := 2873669496544120720) (qs := [2, 5, 17, 29, 971, 75037901803]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_9, List.forall_mem_cons.mpr ⟨pr_59, List.forall_mem_cons.mpr ⟨pr_179, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_218 : Nat.Prime 3016311890752560677 := checkPock_sound (a := 2) (F := 3016311890752560676) (qs := [2, 33547, 22478253575227]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_107, List.forall_mem_cons.mpr ⟨pr_193, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_219 : Nat.Prime 3402352635968291431 := checkPock_sound (a := 3) (F := 2072013984930) (qs := [2, 3, 5, 1291, 53498941]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_66, List.forall_mem_cons.mpr ⟨pr_148, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_220 : Nat.Prime 3444687703262602039 := checkPock_sound (a := 3) (F := 3030809456334) (qs := [2, 3, 11, 73, 629059663]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_19, List.forall_mem_cons.mpr ⟨pr_161, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_221 : Nat.Prime 5516781419939141437 := checkPock_sound (a := 13) (F := 14596088558772) (qs := [2, 3, 7, 31, 79, 70952617]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_10, List.forall_mem_cons.mpr ⟨pr_20, List.forall_mem_cons.mpr ⟨pr_151, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_222 : Nat.Prime 8881289996798205281 := checkPock_sound (a := 3) (F := 8881289996798205280) (qs := [2, 5, 7, 5521, 7489, 25609]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_86, List.forall_mem_cons.mpr ⟨pr_91, List.forall_mem_cons.mpr ⟨pr_105, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_223 : Nat.Prime 9850989147714668677 := checkPock_sound (a := 2) (F := 9850989147714668676) (qs := [2, 3, 107, 569, 8123, 1659915947]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_23, List.forall_mem_cons.mpr ⟨pr_49, List.forall_mem_cons.mpr ⟨pr_93, List.forall_mem_cons.mpr ⟨pr_165, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_224 : Nat.Prime 14914208468601872827 := checkPock_sound (a := 12) (F := 104582583383718) (qs := [2, 3, 11, 67, 23650516369]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_17, List.forall_mem_cons.mpr ⟨pr_176, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_225 : Nat.Prime 33379713795311456071 := checkPock_sound (a := 3) (F := 33379713795311456070) (qs := [2, 3, 5, 1733, 16889, 38015337937]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_71, List.forall_mem_cons.mpr ⟨pr_103, List.forall_mem_cons.mpr ⟨pr_177, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_226 : Nat.Prime 33501067530220908421 := checkPock_sound (a := 2) (F := 351930105780) (qs := [2, 3, 5, 11, 533227433]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_160, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_227 : Nat.Prime 106575479961578463373 := checkPock_sound (a := 2) (F := 106575479961578463372) (qs := [2, 3, 8881289996798205281]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_222, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_228 : Nat.Prime 114386923891348377371 := checkPock_sound (a := 2) (F := 34546262368190) (qs := [2, 5, 3454626236819]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_189, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_229 : Nat.Prime 116626123766040718747 := checkPock_sound (a := 2) (F := 170876010434934) (qs := [2, 3, 7, 21587, 188468821]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_104, List.forall_mem_cons.mpr ⟨pr_157, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_230 : Nat.Prime 173153218114985847787 := checkPock_sound (a := 2) (F := 173153218114985847786) (qs := [2, 3, 449, 691, 1531, 37397, 541529]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_44, List.forall_mem_cons.mpr ⟨pr_55, List.forall_mem_cons.mpr ⟨pr_68, List.forall_mem_cons.mpr ⟨pr_108, List.forall_mem_cons.mpr ⟨pr_129, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩)
private lemma pr_231 : Nat.Prime 228773847782696754743 := checkPock_sound (a := 5) (F := 228773847782696754742) (qs := [2, 114386923891348377371]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_228, fun _ h => nomatch h⟩⟩)
private lemma pr_232 : Nat.Prime 228822382341400090093 := checkPock_sound (a := 2) (F := 228822382341400090092) (qs := [2, 3, 431, 601, 73614864096511]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_42, List.forall_mem_cons.mpr ⟨pr_51, List.forall_mem_cons.mpr ⟨pr_198, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_233 : Nat.Prime 780496301900590749869 := checkPock_sound (a := 2) (F := 780496301900590749868) (qs := [2, 31, 203042742429914347]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_10, List.forall_mem_cons.mpr ⟨pr_209, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_234 : Nat.Prime 830457182017329625093 := checkPock_sound (a := 2) (F := 830457182017329625092) (qs := [2, 3, 103, 881, 762645770672237]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_22, List.forall_mem_cons.mpr ⟨pr_58, List.forall_mem_cons.mpr ⟨pr_201, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_235 : Nat.Prime 1239344273649153107347 := checkPock_sound (a := 2) (F := 1239344273649153107346) (qs := [2, 3, 73, 1867, 1515561401277601]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_19, List.forall_mem_cons.mpr ⟨pr_72, List.forall_mem_cons.mpr ⟨pr_204, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_236 : Nat.Prime 1254657326563823384311 := checkPock_sound (a := 3) (F := 1254657326563823384310) (qs := [2, 3, 5, 8443, 4953442009411439]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_94, List.forall_mem_cons.mpr ⟨pr_206, fun _ h => nomatch h⟩⟩⟩⟩⟩)
private lemma pr_237 : Nat.Prime 2228319779128975004789 := checkPock_sound (a := 2) (F := 66191136524044) (qs := [2, 7, 2363969161573]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_188, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_238 : Nat.Prime 3531074168319989517607 := checkPock_sound (a := 3) (F := 6177699211722) (qs := [2, 3, 1029616535287]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_185, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_239 : Nat.Prime 4075792818275948011909 := checkPock_sound (a := 2) (F := 320725955427996) (qs := [2, 3, 47, 568663041539]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_14, List.forall_mem_cons.mpr ⟨pr_184, fun _ h => nomatch h⟩⟩⟩⟩)
private lemma pr_240 : Nat.Prime 4220838941540875128721 := checkPock_sound (a := 23) (F := 43002357859440) (qs := [2, 3, 5, 7, 17, 167298311]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_1, List.forall_mem_cons.mpr ⟨pr_2, List.forall_mem_cons.mpr ⟨pr_3, List.forall_mem_cons.mpr ⟨pr_6, List.forall_mem_cons.mpr ⟨pr_156, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)
private lemma pr_241 : Nat.Prime 9679968272581379662847 := checkPock_sound (a := 5) (F := 38178123532142) (qs := [2, 11, 1735369251461]) (by decide +kernel) (List.forall_mem_cons.mpr ⟨pr_0, List.forall_mem_cons.mpr ⟨pr_4, List.forall_mem_cons.mpr ⟨pr_187, fun _ h => nomatch h⟩⟩⟩)
private lemma pr_242 : Nat.Prime 12931412066791868607437 := checkECPP_sound (A := 2) (B := 0) (k := 386) (q := 33501067530220908421) (Px := 11585337605349235870330) (Py := 5762652072862591452948) (by decide +kernel) pr_226
private lemma pr_243 : Nat.Prime 22764409556959961565637 := checkECPP_sound (A := 0) (B := 3) (k := 1398162549) (q := 16281661651603) (Px := 13940666748646558172727) (Py := 17162379359991672612131) (by decide +kernel) pr_192
private lemma pr_244 : Nat.Prime 59218400594980842436163 := checkECPP_sound (A := 11481118482700367411089) (B := 47133012718454139898168) (k := 342) (q := 173153218114985847787) (Px := 23801869058317251737164) (Py := 50668869847522968778878) (by decide +kernel) pr_230
private lemma pr_245 : Nat.Prime 81144591248127819989653 := checkECPP_sound (A := 0) (B := 9) (k := 8771615157) (q := 9250815248413) (Px := 68626834562380638161384) (Py := 13758132868684578592547) (by decide +kernel) pr_191
private lemma pr_246 : Nat.Prime 94099299492826580654791 := checkECPP_sound (A := 0) (B := 5) (k := 75) (q := 1254657326563823384311) (Px := 55010518386715725671669) (Py := 29104031570364606692915) (by decide +kernel) pr_236
private lemma pr_247 : Nat.Prime 100435163335241298384259 := checkECPP_sound (A := 0) (B := 6) (k := 3859094181) (q := 26025579740833) (Px := 59910748036780659946949) (Py := 34910529527520941866598) (by decide +kernel) pr_194
private lemma pr_248 : Nat.Prime 103451296533703871453269 := checkECPP_sound (A := 3) (B := 0) (k := 8) (q := 12931412066791868607437) (Px := 97544461859969042582667) (Py := 95570732185506841099955) (by decide +kernel) pr_242
private lemma pr_249 : Nat.Prime 133153036351132760850539 := checkECPP_sound (A := 109904093496173072448056) (B := 102154445877853176313895) (k := 24136) (q := 5516781419939141437) (Px := 10552299855909633176441) (Py := 94486101928559524532560) (by decide +kernel) pr_221
private lemma pr_250 : Nat.Prime 201662630589624184102721 := checkECPP_sound (A := 76137931957307089916299) (B := 152275863914614179832598) (k := 70176) (q := 2873669496544120721) (Px := 184652924684917112089641) (Py := 86732443373441806176373) (by decide +kernel) pr_217
private lemma pr_251 : Nat.Prime 227644095570476138806613 := checkECPP_sound (A := 2) (B := 0) (k := 10) (q := 22764409556959961565637) (Px := 50014739009955253742631) (Py := 130163980207277886545294) (by decide +kernel) pr_243
private lemma pr_252 : Nat.Prime 413805186135064856970077 := checkECPP_sound (A := 1) (B := 0) (k := 4) (q := 103451296533703871453269) (Px := 197384207780750195131584) (Py := 396731721352894813881778) (by decide +kernel) pr_248
private lemma pr_253 : Nat.Prime 416238635720999325504223 := checkECPP_sound (A := 0) (B := 2) (k := 1300847121) (q := 319975060097569) (Px := 204611001012820846728431) (Py := 298333026272233274615801) (by decide +kernel) pr_199
private lemma pr_254 : Nat.Prime 702678405992218775268859 := checkECPP_sound (A := 0) (B := 8) (k := 2081092) (q := 337648891058430181) (Px := 701439601976399370122768) (Py := 204668643765996074356781) (by decide +kernel) pr_210
private lemma pr_255 : Nat.Prime 797738559949669749335803 := checkECPP_sound (A := 0) (B := 9) (k := 189) (q := 4220838941540875128721) (Px := 776246516952093839664860) (Py := 306178959579831187877951) (by decide +kernel) pr_240
private lemma pr_256 : Nat.Prime 2444329681799951823906307 := checkECPP_sound (A := 0) (B := 8) (k := 73228) (q := 33379713795311456071) (Px := 589913308615122944669864) (Py := 845451504568026695381938) (by decide +kernel) pr_225
private lemma pr_257 : Nat.Prime 3669872680216545104090161 := checkECPP_sound (A := 0) (B := 3) (k := 39) (q := 94099299492826580654791) (Px := 2360431953159477243710362) (Py := 3526185183624768940243950) (by decide +kernel) pr_246
private lemma pr_258 : Nat.Prime 4155607738812767010674533 := checkECPP_sound (A := 0) (B := 1) (k := 5004) (q := 830457182017329625093) (Px := 121888176783954068801558) (Py := 832653401782587767719254) (by decide +kernel) pr_234
private lemma pr_259 : Nat.Prime 4992055977621731874556733 := checkECPP_sound (A := 5) (B := 0) (k := 13790338) (q := 361996636892972801) (Px := 1189152247468473851233279) (Py := 3522593326093611562466024) (by decide +kernel) pr_211
private lemma pr_260 : Nat.Prime 12498273030654481479494401 := checkECPP_sound (A := 0) (B := 11) (k := 33872896) (q := 368975626726672981) (Px := 11267133021099264532798270) (Py := 2387211021245604292409423) (by decide +kernel) pr_212
private lemma pr_261 : Nat.Prime 14330852943992900862091891 := checkECPP_sound (A := 1462331933060500087968545) (B := 6726726892078300404655357) (k := 242) (q := 59218400594980842436163) (Px := 10440956547356360296978788) (Py := 14114774288997905902768737) (by decide +kernel) pr_244
private lemma pr_262 : Nat.Prime 14458556486595919472731573 := checkECPP_sound (A := 0) (B := 14) (k := 4197349) (q := 3444687703262602039) (Px := 562162947070357487618048) (Py := 8286168538540130241240923) (by decide +kernel) pr_220
private lemma pr_263 : Nat.Prime 18147992454303366820330387 := checkECPP_sound (A := 0) (B := 4) (k := 170283) (q := 106575479961578463373) (Px := 13248920371664937155941734) (Py := 4133753039685240387658777) (by decide +kernel) pr_227
private lemma pr_264 : Nat.Prime 19563215878886968298700619 := checkECPP_sound (A := 0) (B := 16) (k := 2262150189) (q := 8648062349716453) (Px := 14552411735804082341462091) (Py := 19297299871866870350931110) (by decide +kernel) pr_207
private lemma pr_265 : Nat.Prime 87315524016126113790978991 := checkECPP_sound (A := 0) (B := 4) (k := 2895012831207) (q := 30160669090969) (Px := 57107000967344459583419086) (Py := 46815521313399090185730292) (by decide +kernel) pr_196
private lemma pr_266 : Nat.Prime 229248073118813884450749353 := checkECPP_sound (A := 3) (B := 0) (k := 554) (q := 413805186135064856970077) (Px := 179288389898933906297380820) (Py := 11049359510099430976141445) (by decide +kernel) pr_252
private lemma pr_267 : Nat.Prime 600222969479328630565696081 := checkECPP_sound (A := 0) (B := 2) (k := 465503337) (q := 1289406373212080197) (Px := 18613442778567729966342172) (Py := 458691812714172686038784464) (by decide +kernel) pr_213
private lemma pr_268 : Nat.Prime 1098850292981251551751188271 := checkECPP_sound (A := 0) (B := 13) (k := 76) (q := 14458556486595919472731573) (Px := 223768215278590465179603654) (Py := 366763964312502758755840851) (by decide +kernel) pr_262
private lemma pr_269 : Nat.Prime 1274617251021413486857870549 := checkECPP_sound (A := 0) (B := 11) (k := 1028461) (q := 1239344273649153107347) (Px := 474730986301345973929133842) (Py := 1057821068462814342943335438) (by decide +kernel) pr_235
private lemma pr_270 : Nat.Prime 1388988327400974749207748911 := checkECPP_sound (A := 739169226862507030280146719) (B := 1253609348122127307764495873) (k := 4261508054575) (q := 325938214738289) (Px := 130332291440354905372825940) (Py := 558095307553069218299843279) (by decide +kernel) pr_200
private lemma pr_271 : Nat.Prime 1464279199406443187544289657 := checkECPP_sound (A := 0) (B := 3) (k := 399) (q := 3669872680216545104090161) (Px := 15443571350060777521753567) (Py := 1429171743644167033984577236) (by decide +kernel) pr_257
private lemma pr_272 : Nat.Prime 1899041590403019765874507877 := checkECPP_sound (A := 1) (B := 0) (k := 680667044) (q := 2789971406935155649) (Px := 1877073786707572100743032899) (Py := 1539275200571334252219057235) (by decide +kernel) pr_216
private lemma pr_273 : Nat.Prime 2902372065894393099732265193 := checkECPP_sound (A := 2) (B := 0) (k := 712100) (q := 4075792818275948011909) (Px := 1905348622209617821736616778) (Py := 1130631756468473461980292458) (by decide +kernel) pr_239
private lemma pr_274 : Nat.Prime 3660517056773320773707406089 := checkECPP_sound (A := 2886307512298072966281349859) (B := 2112097967822825158855293629) (k := 16080) (q := 227644095570476138806613) (Px := 3337438356357469780285217705) (Py := 2754653363986384666145514900) (by decide +kernel) pr_251
private lemma pr_275 : Nat.Prime 3939516136394586443867017993 := checkECPP_sound (A := 0) (B := 1) (k := 948) (q := 4155607738812767010674533) (Px := 3475131248483494745993521493) (Py := 1385407421219262032782717176) (by decide +kernel) pr_258
private lemma pr_276 : Nat.Prime 10934440796266788794795875537 := checkECPP_sound (A := 0) (B := 10) (k := 763) (q := 14330852943992900862091891) (Px := 599180792108628217528208463) (Py := 773307950177725433817145630) (by decide +kernel) pr_261
private lemma pr_277 : Nat.Prime 13611688287704061857193477367 := checkECPP_sound (A := 1868766110000186600059957906) (B := 3737532220000373200119915812) (k := 6637376309355) (q := 2050763381988611) (Px := 9475603700250157676886449538) (Py := 9258652376010095267033254863) (by decide +kernel) pr_205
private lemma pr_278 : Nat.Prime 18288346310779406711594567657 := checkECPP_sound (A := 15095142986675065857189166953) (B := 10063428657783377238126111302) (k := 8207236) (q := 2228319779128975004789) (Px := 1403437786748453485641781204) (Py := 13194397431670193806658942446) (by decide +kernel) pr_237
private lemma pr_279 : Nat.Prime 24535662248531729213071903223 := checkECPP_sound (A := 4399302738475038792790717069) (B := 19289976658004512003908413528) (k := 281) (q := 87315524016126113790978991) (Px := 14963209735824338200309151847) (Py := 9766318380215296338966196395) (by decide +kernel) pr_265
private lemma pr_280 : Nat.Prime 26593857032193695008290621649 := checkECPP_sound (A := 8442494295934506351838292585) (B := 23357567552085467573419276156) (k := 199724) (q := 133153036351132760850539) (Px := 650858351556403850178237343) (Py := 14840542573259488484819194240) (by decide +kernel) pr_249
private lemma pr_281 : Nat.Prime 29023720658944261001265954469 := checkECPP_sound (A := 6) (B := 0) (k := 10) (q := 2902372065894393099732265193) (Px := 27151986137226800641062032173) (Py := 27374748218858591936449762345) (by decide +kernel) pr_273
private lemma pr_282 : Nat.Prime 35394202152242348182543421263 := checkECPP_sound (A := 0) (B := 1) (k := 10023636) (q := 3531074168319989517607) (Px := 34609327981501558436389982692) (Py := 13411441993942762486094651616) (by decide +kernel) pr_238
private lemma pr_283 : Nat.Prime 102784067049426004064472399611 := checkECPP_sound (A := 89732122027276670215015586960) (B := 94082770367993114831501191177) (k := 449282416) (q := 228773847782696754743) (Px := 14224124191549702866369024907) (Py := 80751006298739278852460006384) (by decide +kernel) pr_231
private lemma pr_284 : Nat.Prime 109730077864677005187412170059 := checkECPP_sound (A := 42548397539364553031853698579) (B := 20154504097593735646667541419) (k := 6) (q := 18288346310779406711594567657) (Px := 55287007755973605988490499903) (Py := 32717109807814464072641815504) (by decide +kernel) pr_278
private lemma pr_285 : Nat.Prime 176379321801331861695221838089 := checkECPP_sound (A := 2) (B := 0) (k := 35332) (q := 4992055977621731874556733) (Px := 103980948474234640696337355434) (Py := 27925405100203603901487957445) (by decide +kernel) pr_259
private lemma pr_286 : Nat.Prime 226339204995322197328529087419 := checkECPP_sound (A := 0) (B := 2) (k := 2789332) (q := 81144591248127819989653) (Px := 14897869392395753098921755553) (Py := 173100024304421380782499318031) (by decide +kernel) pr_245
private lemma pr_287 : Nat.Prime 633116050837068587718122001353 := checkECPP_sound (A := 3) (B := 0) (k := 64269287210) (q := 9850989147714668677) (Px := 246250246978191203204620488358) (Py := 96944971550081092145834286313) (by decide +kernel) pr_223
private lemma pr_288 : Nat.Prime 1155341467362006096947299780231 := checkECPP_sound (A := 0) (B := 7) (k := 665536310275) (q := 1735955573760683167) (Px := 120483201474837878463313261674) (Py := 178270520815636534894112757656) (by decide +kernel) pr_215
private lemma pr_289 : Nat.Prime 9542707542531795908648597016763 := checkECPP_sound (A := 0) (B := 2) (k := 6517) (q := 1464279199406443187544289657) (Px := 7905406397691549285099819946286) (Py := 1561012267229915203294824346141) (by decide +kernel) pr_271
private lemma pr_290 : Nat.Prime 14084520623786625430434758112353 := checkECPP_sound (A := 3) (B := 0) (k := 11050) (q := 1274617251021413486857870549) (Px := 9815706175041710778977380416917) (Py := 717480367253323246169942881605) (by decide +kernel) pr_269
private lemma pr_291 : Nat.Prime 16569241757566227783299237701573 := checkECPP_sound (A := 0) (B := 3) (k := 164974509) (q := 100435163335241298384259) (Px := 4407802228968516164772290133772) (Py := 6521917971970641509792969911982) (by decide +kernel) pr_247
private lemma pr_292 : Nat.Prime 18030774471481163705801634964841 := checkECPP_sound (A := 1) (B := 0) (k := 23101678288) (q := 780496301900590749869) (Px := 16841107032122236941061232199214) (Py := 14646569526951548075689955304375) (by decide +kernel) pr_233
private lemma pr_293 : Nat.Prime 29078383125590641151580510178837 := checkECPP_sound (A := 0) (B := 6) (k := 1602292) (q := 18147992454303366820330387) (Px := 15151317593632320295599381913340) (Py := 4791706303392909628655505353750) (by decide +kernel) pr_263
private lemma pr_294 : Nat.Prime 52202528323364673995278076865511 := checkECPP_sound (A := 0) (B := 13) (k := 13251) (q := 3939516136394586443867017993) (Px := 11700233001015338881783863588555) (Py := 48997189814135176031836069127456) (by decide +kernel) pr_275
private lemma pr_295 : Nat.Prime 437773476710905641097796857013093 := checkECPP_sound (A := 2) (B := 0) (k := 2482) (q := 176379321801331861695221838089) (Px := 132084079276764932815734852191266) (Py := 216544993318344355929792195736426) (by decide +kernel) pr_285
private lemma pr_296 : Nat.Prime 470106528775284175070746416601111 := checkECPP_sound (A := 0) (B := 7) (k := 2077) (q := 226339204995322197328529087419) (Px := 321542551441974536680195355067709) (Py := 123718979119868734482031603160160) (by decide +kernel) pr_286
private lemma pr_297 : Nat.Prime 812205051555490229647997235180937 := checkECPP_sound (A := 0) (B := 7) (k := 703) (q := 1155341467362006096947299780231) (Px := 428997567463382819859335105873397) (Py := 459987573277742460745027489954591) (by decide +kernel) pr_288
private lemma pr_298 : Nat.Prime 823545972260535107518574707255889 := checkECPP_sound (A := 705896547651887235015921177647887) (B := 588247123043239362513267648039885) (k := 433664) (q := 1899041590403019765874507877) (Px := 598982642441014293730999281559602) (Py := 221080718761089869390297271907530) (by decide +kernel) pr_272
private lemma pr_299 : Nat.Prime 1224969248822674244758919588236943 := checkECPP_sound (A := 1164428912937543085687072851050634) (B := 206521963323787551346817405457951) (k := 2040857) (q := 600222969479328630565696081) (Px := 73188398142762281260597690334662) (Py := 562488172512818344477211410647847) (by decide +kernel) pr_267
private lemma pr_300 : Nat.Prime 1410319586325852469031209811358007 := checkECPP_sound (A := 0) (B := 17) (k := 3) (q := 470106528775284175070746416601111) (Px := 403342434602921944229471643263887) (Py := 293090404061729608765093545234262) (by decide +kernel) pr_296
private lemma pr_301 : Nat.Prime 1461670793054210807186574522207721 := checkECPP_sound (A := 0) (B := 13) (k := 28) (q := 52202528323364673995278076865511) (Px := 370246473500725875545410393618123) (Py := 700436843571239677067498332154656) (by decide +kernel) pr_294
private lemma pr_302 : Nat.Prime 1855658802683743752204886977488599 := checkECPP_sound (A := 0) (B := 2) (k := 2640836529) (q := 702678405992218775268859) (Px := 321638799154763787355194379722637) (Py := 1219926311596270033324506916850924) (by decide +kernel) pr_254
private lemma pr_303 : Nat.Prime 2269986120786573206311995565134203 := checkECPP_sound (A := 2123963621788606508829937370885792) (B := 2075289455455950943002584639469655) (k := 22085) (q := 102784067049426004064472399611) (Px := 659060881887815000791719647487124) (Py := 120296636376505222753895126574041) (by decide +kernel) pr_283
private lemma pr_304 : Nat.Prime 2646132864428748447169188923778889 := checkECPP_sound (A := 0) (B := 13) (k := 91) (q := 29078383125590641151580510178837) (Px := 816533923126962266923730214303399) (Py := 406947890759256973301923960639683) (by decide +kernel) pr_293
private lemma pr_305 : Nat.Prime 2847575281290339394144769366885809 := checkECPP_sound (A := 0) (B := 1) (k := 98112) (q := 29023720658944261001265954469) (Px := 1374529984626466213652382247223642) (Py := 742420238331997441221562592081921) (by decide +kernel) pr_281
private lemma pr_306 : Nat.Prime 3120465366407897368233952816592221 := checkECPP_sound (A := 0) (B := 4) (k := 327) (q := 9542707542531795908648597016763) (Px := 1086610056100411269985100849119459) (Py := 981347523141051098894457248174847) (by decide +kernel) pr_289
private lemma pr_307 : Nat.Prime 3245539404866609364746839829475697 := checkECPP_sound (A := 2) (B := 0) (k := 180) (q := 18030774471481163705801634964841) (Px := 2310226938031041020849520931239982) (Py := 2896600334559609118287661530690547) (by decide +kernel) pr_292
private lemma pr_308 : Nat.Prime 4120674141212976984754336961781649 := checkECPP_sound (A := 2) (B := 0) (k := 1366129992672900) (q := 3016311890752560677) (Px := 382534830195180431621799665469957) (Py := 3963588273610394061263679697228140) (by decide +kernel) pr_218
private lemma pr_309 : Nat.Prime 7604453504635020255719529830478061 := checkECPP_sound (A := 0) (B := 4) (k := 33232996819731) (q := 228822382341400090093) (Px := 7026138819504337569677379073325258) (Py := 844455056341650325756442902460753) (by decide +kernel) pr_232
private lemma pr_310 : Nat.Prime 9400310509199685795448911983529181 := checkECPP_sound (A := 0) (B := 2) (k := 752128753) (q := 12498273030654481479494401) (Px := 8237894055832438897506750576941292) (Py := 2345229500189276303091605438353383) (by decide +kernel) pr_260
private lemma pr_311 : Nat.Prime 20283915782808682074934537859136997 := checkECPP_sound (A := 0) (B := 1) (k := 5961732352012944) (q := 3402352635968291431) (Px := 2066635071964941674091573459739982) (Py := 16573959340650272094324482428537762) (by decide +kernel) pr_219
private lemma pr_312 : Nat.Prime 36942920496116000695148719126936363 := checkECPP_sound (A := 0) (B := 2) (k := 33619612) (q := 1098850292981251551751188271) (Px := 438646038139402788348422152288340) (Py := 1636752286192909449337655970745583) (by decide +kernel) pr_268
private lemma pr_313 : Nat.Prime 152089070092700404822903702863995909 := checkECPP_sound (A := 1) (B := 0) (k := 20) (q := 7604453504635020255719529830478061) (Px := 135225923683480496090527310324386737) (Py := 37092953736610923016442654551592310) (by decide +kernel) pr_309
private lemma pr_314 : Nat.Prime 156397741423997200740087155121528523 := checkECPP_sound (A := 0) (B := 9) (k := 4418739) (q := 35394202152242348182543421263) (Px := 87250486259725146172642380556544911) (Py := 87675975460485972805908264142214830) (by decide +kernel) pr_282
private lemma pr_315 : Nat.Prime 221719434036904039183064943755062909 := checkECPP_sound (A := 17894354171803011072819678097160458) (B := 85836047460170020442901433316461275) (k := 181) (q := 1224969248822674244758919588236943) (Px := 175775291302024843133495307729780704) (Py := 5207270441228989046764845201912905) (by decide +kernel) pr_299
private lemma pr_316 : Nat.Prime 357460881445282148922275928360082537 := checkECPP_sound (A := 0) (B := 5) (k := 23967807758475847) (q := 14914208468601872827) (Px := 256104055110261450249043315032895352) (Py := 80931392479035712359190239516992672) (by decide +kernel) pr_224
private lemma pr_317 : Nat.Prime 367997151687940351385656541116608391 := checkECPP_sound (A := 0) (B := 2) (k := 27035379) (q := 13611688287704061857193477367) (Px := 193186730558612160941426231747382694) (Py := 111288554830858162386611809674912500) (by decide +kernel) pr_277
private lemma pr_318 : Nat.Prime 583444396996811377212963196958422747 := checkECPP_sound (A := 0) (B := 2) (k := 53358412) (q := 10934440796266788794795875537) (Px := 142279663784041442587897812730040399) (Py := 338865767340195306111071385205570636) (by decide +kernel) pr_276
private lemma pr_319 : Nat.Prime 587271794261229436619663852913766097 := checkECPP_sound (A := 101873678596335718597288627546265513) (B := 203747357192671437194577255092531026) (k := 2912149824408) (q := 201662630589624184102721) (Px := 253202081954633541978854240154509478) (Py := 402951301581227994819036450890211851) (by decide +kernel) pr_250
private lemma pr_320 : Nat.Prime 1174543588522458875172743285377743821 := checkECPP_sound (A := 7) (B := 0) (k := 2) (q := 587271794261229436619663852913766097) (Px := 842136829986344316717881093278658376) (Py := 577333797127749137955362479246847783) (by decide +kernel) pr_319
private lemma pr_321 : Nat.Prime 1570382318728366601583031871481768689 := checkECPP_sound (A := 15) (B := 0) (k := 2480402) (q := 633116050837068587718122001353) (Px := 704566221322587112095628787627461204) (Py := 625733406775752496408861759627052290) (by decide +kernel) pr_287
private lemma pr_322 : Nat.Prime 2212565993562593709746767878564944149 := checkECPP_sound (A := 0) (B := 3) (k := 777) (q := 2847575281290339394144769366885809) (Px := 1311087752027371480794301036428794843) (Py := 168775731010985755721937138228053357) (by decide +kernel) pr_305
private lemma pr_323 : Nat.Prime 5292309261427793932662621138438032297 := checkECPP_sound (A := 1) (B := 0) (k := 1696) (q := 3120465366407897368233952816592221) (Px := 3846277655371262784149292001386584444) (Py := 1694412868832282393948377485543359426) (by decide +kernel) pr_306
private lemma pr_324 : Nat.Prime 5513996587118841987163320357427372517 := checkECPP_sound (A := 4) (B := 0) (k := 24052531880) (q := 229248073118813884450749353) (Px := 2285463585332797141067108407754900951) (Py := 4002707456082155149745978355715906841) (by decide +kernel) pr_266
private lemma pr_325 : Nat.Prime 7266280845721343232735562064808810169 := checkECPP_sound (A := 7) (B := 0) (k := 2746) (q := 2646132864428748447169188923778889) (Px := 1875543103431316349150112850145230977) (Py := 456895673882729828984161307542822596) (by decide +kernel) pr_304
private lemma pr_326 : Nat.Prime 14407705409542841189245734401412739249 := checkECPP_sound (A := 0) (B := 2) (k := 17739) (q := 812205051555490229647997235180937) (Px := 9236887205219473101220214956612612348) (Py := 7402167162099057982554198004939123869) (by decide +kernel) pr_297
private lemma pr_327 : Nat.Prime 18482124739587357436293754921629350089 := checkECPP_sound (A := 0) (B := 1) (k := 7561224198684) (q := 2444329681799951823906307) (Px := 3574478144094682444200662185015635427) (Py := 17248082434931839184386623994958024411) (by decide +kernel) pr_256
private lemma pr_328 : Nat.Prime 18624432459099939289215408644303866111 := checkECPP_sound (A := 0) (B := 1) (k := 84) (q := 221719434036904039183064943755062909) (Px := 9497319172089020565397786944880916168) (Py := 379938043290912040110221240477361278) (by decide +kernel) pr_315
private lemma pr_329 : Nat.Prime 27528121686778773272945570218383292127 := checkECPP_sound (A := 17085897531667527379379600989604934568) (B := 2214557792185427161937877253608859003) (k := 1121963671) (q := 24535662248531729213071903223) (Px := 24280691631238600461073810353497415091) (Py := 14894010565094720483497115313158390865) (by decide +kernel) pr_279
private lemma pr_330 : Nat.Prime 114523053537959602175112913589955169081 := checkECPP_sound (A := 0) (B := 19) (k := 3100) (q := 36942920496116000695148719126936363) (Px := 54877903834025048015017351352935463586) (Py := 25307653370398076798869575371497347934) (by decide +kernel) pr_312
private lemma pr_331 : Nat.Prime 291973644415742240780265900692069314217 := checkECPP_sound (A := 7) (B := 0) (k := 31060) (q := 9400310509199685795448911983529181) (Px := 117249268240159311367625622681191490070) (Py := 91846084827430917564288572488626358307) (by decide +kernel) pr_310
private lemma pr_332 : Nat.Prime 594172366443922790364036673565719526773 := checkECPP_sound (A := 0) (B := 7) (k := 144193) (q := 4120674141212976984754336961781649) (Px := 480908813912752686278161020057093999908) (Py := 398959902319327858072019542356158555236) (by decide +kernel) pr_308
private lemma pr_333 : Nat.Prime 1136958193689740191146236749090799852453 := checkECPP_sound (A := 4) (B := 0) (k := 968) (q := 1174543588522458875172743285377743821) (Px := 136913474842461881124649771712834361007) (Py := 190096698083729827406533771839877587967) (by decide +kernel) pr_320
private lemma pr_334 : Nat.Prime 4073452857257099877408821606617232193697 := checkECPP_sound (A := 0) (B := 4) (k := 2888319) (q := 1410319586325852469031209811358007) (Px := 3676833108812923917719149549798826663267) (Py := 2629381990889673843486744697196301637634) (by decide +kernel) pr_300
private lemma pr_335 : Nat.Prime 4487083834944940043490127945596476643103 := checkECPP_sound (A := 0) (B := 1) (k := 2028) (q := 2212565993562593709746767878564944149) (Px := 3323450825113334743677647491756066874337) (Py := 4409301841891864587922767734945116815482) (by decide +kernel) pr_322
private lemma pr_336 : Nat.Prime 4535196897402176890390502940534269983807 := checkECPP_sound (A := 0) (B := 1) (k := 12324) (q := 367997151687940351385656541116608391) (Px := 2590698415600474009614636405702174438875) (Py := 3211739721531970603862657458731004583212) (by decide +kernel) pr_317
private lemma pr_337 : Nat.Prime 4671578310651875852378428781466261052729 := checkECPP_sound (A := 3485145723819653413679145281411337610526) (B := 3757036524968704389214397750173924231122) (k := 16) (q := 291973644415742240780265900692069314217) (Px := 2506711264192540208631384121782956305797) (Py := 845168285778258416623617744632911931944) (by decide +kernel) pr_331
private lemma pr_338 : Nat.Prime 4921936933065100778218663363193093504869 := checkECPP_sound (A := 0) (B := 1) (k := 8436) (q := 583444396996811377212963196958422747) (Px := 2558309852457058841922245781706808907000) (Py := 1319888732753349595754024315908826883306) (by decide +kernel) pr_318
private lemma pr_339 : Nat.Prime 5182408321277405555284644328098618323449 := checkECPP_sound (A := 2273913855254371825277956184777965182734) (B := 4970881451021184920375067008584389004122) (k := 367950636) (q := 14084520623786625430434758112353) (Px := 2769541529638987420266933603252704854615) (Py := 2010016284074376608121713458173024162187) (by decide +kernel) pr_290
private lemma pr_340 : Nat.Prime 6817136470042975862007359754417169463713 := checkECPP_sound (A := 0) (B := 2) (k := 19071) (q := 357460881445282148922275928360082537) (Px := 2765472187967378930520538957796901535256) (Py := 1604752013687435263085550494899512557431) (by decide +kernel) pr_316
private lemma pr_341 : Nat.Prime 8113792474415811144276863919223101663563 := checkECPP_sound (A := 7856211760942293330172836493216019071061) (B := 7770351523117787392138160684546991540227) (k := 2216570049688) (q := 3660517056773320773707406089) (Px := 2466798859423370162787249429414852582638) (Py := 4080826229216205131794235138858091451686) (by decide +kernel) pr_274
private lemma pr_342 : Nat.Prime 8615879477604448522492915369678813244381 := checkECPP_sound (A := 5470399668320284776185978012494484599605) (B := 3646933112213523184123985341662989733070) (k := 1628) (q := 5292309261427793932662621138438032297) (Px := 7098679678542493301166082944682252620159) (Py := 8369348142231343510736869598246610159996) (by decide +kernel) pr_323
private lemma pr_343 : Nat.Prime 10635107615197422304676522007626525724521 := checkECPP_sound (A := 2) (B := 0) (k := 399908430068) (q := 26593857032193695008290621649) (Px := 90301171734700536912122004904662394070) (Py := 71015419387477800925005799271671860430) (by decide +kernel) pr_280
private lemma pr_344 : Nat.Prime 12066175229192007823465249872718022373589 := checkECPP_sound (A := 4) (B := 0) (k := 27562600) (q := 437773476710905641097796857013093) (Px := 7246623960155248380163430788527439746513) (Py := 7186585250393686350848110095091016064784) (by decide +kernel) pr_295
private lemma pr_345 : Nat.Prime 57255691303043713213082428037787651382661 := checkECPP_sound (A := 4) (B := 0) (k := 39171400) (q := 1461670793054210807186574522207721) (Px := 51082244866647292645580464182296694829437) (Py := 32839840817576794852907618925997657237775) (by decide +kernel) pr_301
private lemma pr_346 : Nat.Prime 100883617035085062498681060171403596527437 := checkECPP_sound (A := 0) (B := 5) (k := 126462004094988121) (q := 797738559949669749335803) (Px := 23517787167447618690434343121283869899341) (Py := 42618363424283993255680200912201024052532) (by decide +kernel) pr_255
private lemma pr_347 : Nat.Prime 112091948086243304452682328271404734676089 := checkECPP_sound (A := 5) (B := 0) (k := 7780) (q := 14407705409542841189245734401412739249) (Px := 66798051502623035238958715270521205183554) (Py := 79250169058724518307414551998877988178379) (by decide +kernel) pr_326
private lemma pr_348 : Nat.Prime 191749107887264005546268160820290636637849 := checkECPP_sound (A := 0) (B := 11) (k := 37) (q := 5182408321277405555284644328098618323449) (Px := 691271381939835259615097743076016192729) (Py := 190980393717486507038603437033695595772003) (by decide +kernel) pr_339
private lemma pr_349 : Nat.Prime 749343000435804987262851366914611599425989 := checkECPP_sound (A := 0) (B := 2) (k := 403815076) (q := 1855658802683743752204886977488599) (Px := 296335968451991141119528460839238887021064) (Py := 437827027326121111234420609149818489309356) (by decide +kernel) pr_302
private lemma pr_350 : Nat.Prime 1063510761519742230465882313359524196276001 := checkECPP_sound (A := 3) (B := 0) (k := 100) (q := 10635107615197422304676522007626525724521) (Px := 904879005547903033070746455844206201202475) (Py := 280428503143978978601928463454364109328304) (by decide +kernel) pr_343
private lemma pr_351 : Nat.Prime 1108767863957001936436513546654466386526689 := checkECPP_sound (A := 1) (B := 0) (k := 1346333904) (q := 823545972260535107518574707255889) (Px := 61808727394392781422907677999439731777035) (Py := 504817461559749919551693800206976963114234) (by decide +kernel) pr_298
private lemma pr_352 : Nat.Prime 1120919480862433044528885394721670606248609 := checkECPP_sound (A := 3) (B := 0) (k := 10) (q := 112091948086243304452682328271404734676089) (Px := 69266284602395674319188004325587666581640) (Py := 596743956775380685493544132200211168802820) (by decide +kernel) pr_347
private lemma pr_353 : Nat.Prime 1556536604565769009229411411751553788313939 := checkECPP_sound (A := 0) (B := 4) (k := 129) (q := 12066175229192007823465249872718022373589) (Px := 37005387998738357526599922156672096622794) (Py := 915192501344957246597676016417522113527680) (by decide +kernel) pr_344
private lemma pr_354 : Nat.Prime 1952325668250746037203060230423607354098369 := checkECPP_sound (A := 1) (B := 0) (k := 601541200) (q := 3245539404866609364746839829475697) (Px := 26611486645532380752516298356276521703421) (Py := 482698415519007997109762228175124028126332) (by decide +kernel) pr_307
private lemma pr_355 : Nat.Prime 4669609813697307027689451680083937763128683 := checkECPP_sound (A := 0) (B := 9) (k := 3) (q := 1556536604565769009229411411751553788313939) (Px := 3083531413861220592121736796767490017304119) (Py := 3916077404162185457713714679017302813775146) (by decide +kernel) pr_353
private lemma pr_356 : Nat.Prime 11146385849215375783777231263605453851195421 := checkECPP_sound (A := 3) (B := 0) (k := 2386) (q := 4671578310651875852378428781466261052729) (Px := 10533346377895108207607987230417899797763020) (Py := 3864600387664261724473835492250374119377446) (by decide +kernel) pr_337
private lemma pr_357 : Nat.Prime 15737844257473269749791666680806088416430589 := checkECPP_sound (A := 0) (B := 1) (k := 156) (q := 100883617035085062498681060171403596527437) (Px := 13694565892480358397173497678771511852020286) (Py := 10917217480017803704283297021925813033268495) (by decide +kernel) pr_346
private lemma pr_358 : Nat.Prime 18678439254789228110749936841890513885850987 := checkECPP_sound (A := 57101145381322007459225415693722863863596) (B := 12528427697034581417112258448851973075718786) (k := 4) (q := 4669609813697307027689451680083937763128683) (Px := 932939635717212868359347559950087205816920) (Py := 2402746795867588054301218152018480715038089) (by decide +kernel) pr_355
private lemma pr_359 : Nat.Prime 36772139414481493650038130648859519753325977 := checkECPP_sound (A := 0) (B := 15) (k := 61888) (q := 594172366443922790364036673565719526773) (Px := 8657373955941730765001195932872437489061857) (Py := 14180989161598439718071893695158728637757472) (by decide +kernel) pr_332
private lemma pr_360 : Nat.Prime 54038796083535101133082012461719411006772583 := checkECPP_sound (A := 46318968071601515256927439252902352291519339) (B := 38599140059667929380772866044085293576266095) (k := 6272) (q := 8615879477604448522492915369678813244381) (Px := 20648790576702047862887853745800989751026624) (Py := 8953618051138186182830950952100848290843386) (by decide +kernel) pr_342
private lemma pr_361 : Nat.Prime 75683643044016303713547988058375771542034987 := checkECPP_sound (A := 6178256575021739078656978617010267064655902) (B := 58693437462706521247241296861597537114231194) (k := 48194406) (q := 1570382318728366601583031871481768689) (Px := 70605749054469627442030061671390058240379501) (Py := 35085014424293479837827135739166786786942944) (by decide +kernel) pr_321
private lemma pr_362 : Nat.Prime 157068268722976514172984929414216441774034487 := checkECPP_sound (A := 0) (B := 4) (k := 38559) (q := 4073452857257099877408821606617232193697) (Px := 33189101475616010490532847004645926832035419) (Py := 58357650651676298459455610155875708148435114) (by decide +kernel) pr_334
private lemma pr_363 : Nat.Prime 217092631445469442976270767191162080810846309 := checkECPP_sound (A := 44796892203033377122087618626747730960968284) (B := 102228805283845399073482001481552514244260959) (k := 26756) (q := 8113792474415811144276863919223101663563) (Px := 11760543134069675250097834809073085171141246) (Py := 136830404145855355478042774478564247808417242) (by decide +kernel) pr_341
private lemma pr_364 : Nat.Prime 278407686911917117231986099570590939718188369 := checkECPP_sound (A := 1) (B := 0) (k := 50491088) (q := 5513996587118841987163320357427372517) (Px := 27829953026543327076509328829323876368821335) (Py := 62369086036093506407868565836778922738630696) (by decide +kernel) pr_324
private lemma pr_365 : Nat.Prime 641540261786334329445974948229369465747088423 := checkECPP_sound (A := 0) (B := 4) (k := 94107) (q := 6817136470042975862007359754417169463713) (Px := 279396497658802769730506241585519914401304842) (Py := 551055285280642700332687834978103151312971724) (by decide +kernel) pr_340
private lemma pr_366 : Nat.Prime 716012804496794855185269304892356714929126019 := checkECPP_sound (A := 0) (B := 2) (k := 38444812) (q := 18624432459099939289215408644303866111) (Px := 379020991819621940632198515559955990721858093) (Py := 28940022715286713391263039169419608178498709) (by decide +kernel) pr_328
private lemma pr_367 : Nat.Prime 1954166758075205044785805476429972571936501897 := checkECPP_sound (A := 0) (B := 2) (k := 17063523) (q := 114523053537959602175112913589955169081) (Px := 757098411634176718241395448363331283844629856) (Py := 69546114911422345762765562246669644963057517) (by decide +kernel) pr_330
private lemma pr_368 : Nat.Prime 2525992175355273435490294110418510093012408129 := checkECPP_sound (A := 0) (B := 11) (k := 513211) (q := 4921936933065100778218663363193093504869) (Px := 577588726404558548360426092241329203646450530) (Py := 558791412399568876516516017561671013430900932) (by decide +kernel) pr_338
private lemma pr_369 : Nat.Prime 7058300700146725004233169113786415203876661023 := checkECPP_sound (A := 0) (B := 3) (k := 347975251708) (q := 20283915782808682074934537859136997) (Px := 2677380152813030057266292092726675629430185387) (Py := 6861899659376381216848251899314436020411373039) (by decide +kernel) pr_311
private lemma pr_370 : Nat.Prime 7795415233533679282495442770012704468829614173 := checkECPP_sound (A := 6805521235624640643448402418265059456914742530) (B := 1938542412571867334800454022172471481666623629) (k := 28) (q := 278407686911917117231986099570590939718188369) (Px := 2469345722158564271175195394126985378135055034) (Py := 6867877961319754616523678793012553663520334930) (by decide +kernel) pr_364
private lemma pr_371 : Nat.Prime 12502527400923707841013137608774712838517655389 := checkECPP_sound (A := 1) (B := 0) (k := 340) (q := 36772139414481493650038130648859519753325977) (Px := 7894424948070787283449104612601988787083662804) (Py := 6868187754544856668217434053924744021328917549) (by decide +kernel) pr_359
private lemma pr_372 : Nat.Prime 103193852550995569811651039452928249133115627327 := checkECPP_sound (A := 0) (B := 2) (k := 657) (q := 157068268722976514172984929414216441774034487) (Px := 82251306256618936221532066451627751566932461030) (Py := 64830086783700755791922599260478795900293832824) (by decide +kernel) pr_362
private lemma pr_373 : Nat.Prime 134704892371757913639287601656029277821863057037 := checkECPP_sound (A := 2) (B := 0) (k := 2352690) (q := 57255691303043713213082428037787651382661) (Px := 77143302292091225650782872153113220371817650073) (Py := 69974949854427239076357367127497444659997000319) (by decide +kernel) pr_345
private lemma pr_374 : Nat.Prime 217292415662933435435372628142760724347502833101 := checkECPP_sound (A := 0) (B := 19) (k := 13807) (q := 15737844257473269749791666680806088416430589) (Px := 203166480324238664023128038809096959819536350691) (Py := 7543949419284444172719873159302634361210600939) (by decide +kernel) pr_357
private lemma pr_375 : Nat.Prime 275273727305722275165092799080525188774989157273 := checkECPP_sound (A := 0) (B := 3) (k := 39) (q := 7058300700146725004233169113786415203876661023) (Px := 39043900149007114631163373543429633166781701968) (Py := 204109117552492348130462202258146433385878351578) (by decide +kernel) pr_369
private lemma pr_376 : Nat.Prime 288298057129793818167677545000401687811368171653 := checkECPP_sound (A := 1) (B := 0) (k := 253569620) (q := 1136958193689740191146236749090799852453) (Px := 141448570346843909342272628208434633009688166795) (Py := 282006115860472472141611075933689683448105724857) (by decide +kernel) pr_333
private lemma pr_377 : Nat.Prime 457646724423472675734687495408528546479116757773 := checkECPP_sound (A := 0) (B := 19) (k := 2926172208477) (q := 156397741423997200740087155121528523) (Px := 192041817223864918604525816481490401243255352063) (Py := 13445684676967129919218773283557866588725098191) (by decide +kernel) pr_314
private lemma pr_378 : Nat.Prime 756155277652766890402057948691232333476472584137 := checkECPP_sound (A := 0) (B := 1) (k := 40912789428) (q := 18482124739587357436293754921629350089) (Px := 345963702343845319725695619675477879840741109093) (Py := 491435763935120950754343516473846824380889003797) (by decide +kernel) pr_327
private lemma pr_379 : Nat.Prime 1153192228519175272670708461866435918186429941993 := checkECPP_sound (A := 174836663871361541366254644722143292980329382625) (B := 349673327742723082732509289444286585960658765250) (k := 4) (q := 288298057129793818167677545000401687811368171653) (Px := 706609654962244835153220718118271068839328725455) (Py := 196879903472198141708236423034384791875956182916) (by decide +kernel) pr_376
private lemma pr_380 : Nat.Prime 1670647583323540004722205815333642404819359086777 := checkECPP_sound (A := 0) (B := 2) (k := 368373771) (q := 4535196897402176890390502940534269983807) (Px := 744215987822208233908030289673068961817173968766) (Py := 26084377873842570857146201186619672725390024758) (by decide +kernel) pr_336
private lemma pr_381 : Nat.Prime 4612768914076701090682832703741927406803204738101 := checkECPP_sound (A := 1) (B := 0) (k := 4) (q := 1153192228519175272670708461866435918186429941993) (Px := 1139082929471722371942133533014705242552758290802) (Py := 2946849802310139572942501101896268530283123595907) (by decide +kernel) pr_379
private lemma pr_382 : Nat.Prime 8933691761706509408146610893179884739003535327609 := checkECPP_sound (A := 0) (B := 4) (k := 12477) (q := 716012804496794855185269304892356714929126019) (Px := 1031371382267858358450694472280666573583550944456) (Py := 3305336239825300057078213430582248358862913020754) (by decide +kernel) pr_366
private lemma pr_383 : Nat.Prime 40076229715596645191309071280635313674253046961847 := checkECPP_sound (A := 9782462010888667794457234042906869757129420459345) (B := 33239127817656875323844203549028122287588311614128) (k := 35752996) (q := 1120919480862433044528885394721670606248609) (Px := 12089030772912862737696867755823751495107886714370) (Py := 5908256142211095838037269641436526004537740993622) (by decide +kernel) pr_352
private lemma pr_384 : Nat.Prime 69582279577631196323784431787798857461423784057041 := checkECPP_sound (A := 0) (B := 1) (k := 62756400) (q := 1108767863957001936436513546654466386526689) (Px := 20705745106965445495465984102779506983919348838417) (Py := 22436955228685373961164230043248384368837529614955) (by decide +kernel) pr_351
private lemma pr_385 : Nat.Prime 71571169099487791542924141386505920273469421896409 := checkECPP_sound (A := 3) (B := 0) (k := 260) (q := 275273727305722275165092799080525188774989157273) (Px := 37510052364904345806085486628652387107198187711711) (Py := 19133655347229451443787826758722462263688640497950) (by decide +kernel) pr_375
private lemma pr_386 : Nat.Prime 94404641943218067442370493385995234471563327438077 := checkECPP_sound (A := 0) (B := 15) (k := 1746979) (q := 54038796083535101133082012461719411006772583) (Px := 85984776264841799075800228838545528220802112218882) (Py := 23766112410343125274282000685841970146095229276739) (by decide +kernel) pr_360
private lemma pr_387 : Nat.Prime 104328984929056521079579205521013581246423123841797 := checkECPP_sound (A := 0) (B := 13) (k := 1011) (q := 103193852550995569811651039452928249133115627327) (Px := 102649597379260591135667611035619587766193865238471) (Py := 27056049225774890840571812789669319112668954851896) (by decide +kernel) pr_372
private lemma pr_388 : Nat.Prime 267191513085140560270291790093055919306331433472901 := checkECPP_sound (A := 178555459295833960203135066491907075551050726653356) (B := 149010108032731760180749491958190794299290491046841) (k := 21371) (q := 12502527400923707841013137608774712838517655389) (Px := 212635024177130874466218582660403027771926974769792) (Py := 171658972965885505959136521863922534643254073886301) (by decide +kernel) pr_371
private lemma pr_389 : Nat.Prime 286284676397951166171696592797162423477822169596497 := checkECPP_sound (A := 9) (B := 0) (k := 4) (q := 71571169099487791542924141386505920273469421896409) (Px := 163129988435089257592588775434448338586880485876948) (Py := 229026175715181889829912818881297053508997120010308) (by decide +kernel) pr_385
private lemma pr_390 : Nat.Prime 346056868503046080139329881994680424866640260556961 := checkECPP_sound (A := 0) (B := 11) (k := 2569) (q := 134704892371757913639287601656029277821863057037) (Px := 182300673143874852531257894647202490501303250105073) (Py := 182728900200125839116677058253008601741598942229046) (by decide +kernel) pr_373
private lemma pr_391 : Nat.Prime 377618567772872269769481993363031244206711727249953 := checkECPP_sound (A := 2) (B := 0) (k := 4) (q := 94404641943218067442370493385995234471563327438077) (Px := 256133379837514427909756250943539832938878243070922) (Py := 125971026019688045741701274841051857352661647037702) (by decide +kernel) pr_386
private lemma pr_392 : Nat.Prime 388250049336456237581729146439686852342226621241091 := checkECPP_sound (A := 320900550982173012695102661853210561629799554291102) (B := 213933700654782008463401774568807041086533036194068) (k := 153702) (q := 2525992175355273435490294110418510093012408129) (Px := 48028504903316889183639725114695768809197838165877) (Py := 186727599056803617045634387852607104701298453344238) (by decide +kernel) pr_368
private lemma pr_393 : Nat.Prime 875021157596850713313829748886829136162722633993333 := checkECPP_sound (A := 0) (B := 2) (k := 447772) (q := 1954166758075205044785805476429972571936501897) (Px := 517956964535025355859131813333320759204852460571033) (Py := 104054963827027526420075577624373686118515479018732) (by decide +kernel) pr_367
private lemma pr_394 : Nat.Prime 1145138705591804664686786323762893913803493852959091 := checkECPP_sound (A := 745222159741214089914499716106369787578061633349745) (B := 878527675024744281505261918658544496319872373219527) (k := 4) (q := 286284676397951166171696592797162423477822169596497) (Px := 152814589934649968230563602144307073957814434366488) (Py := 103415665031497174051645730821260730501904136432662) (by decide +kernel) pr_389
private lemma pr_395 : Nat.Prime 2855934325124048236985629035685506452813495917935439 := checkECPP_sound (A := 2480224642601583758778226947622356480829232975277178) (B := 2605461203442405251514027643643406471490653956163265) (k := 13155372) (q := 217092631445469442976270767191162080810846309) (Px := 820620225781908115228871943129468530235030139773911) (Py := 2270466648974828847634368091178239217998237474211503) (by decide +kernel) pr_363
private lemma pr_396 : Nat.Prime 3663894962672790176053079162277145614325584300382087 := checkECPP_sound (A := 0) (B := 2) (k := 504232500843981) (q := 7266280845721343232735562064808810169) (Px := 1697151831341567962957402182990355795882900281882505) (Py := 3459146167942535787419585442806935543200754002863429) (by decide +kernel) pr_325
private lemma pr_397 : Nat.Prime 3996591179585353031797330772056319601972336016683599 := checkECPP_sound (A := 606216871768789353249226949198175581292573537436594) (B := 1496815008392565971230615505572712845374564502476239) (k := 6229681) (q := 641540261786334329445974948229369465747088423) (Px := 3340064801722278292993774219102128639431246720616047) (Py := 2206926925769663701959678649759552793449028926212679) (by decide +kernel) pr_365
private lemma pr_398 : Nat.Prime 8936999226578051877661922895581674949358429472541549 := checkECPP_sound (A := 1) (B := 0) (k := 801784484) (q := 11146385849215375783777231263605453851195421) (Px := 912535049146655946227348881056120642629481928906141) (Py := 4671569337770858177479582613386306394969023674692675) (by decide +kernel) pr_356
private lemma pr_399 : Nat.Prime 11345006740606679063167435608090571532880136081386299 := checkECPP_sound (A := 8815438380677923996879268634300410750098839971034059) (B := 7972248927368338974783212976370357155838407934249979) (k := 607385156) (q := 18678439254789228110749936841890513885850987) (Px := 9102209680573450620825326026154222876190785895443376) (Py := 6421204532395327358795359496001571952546499860396252) (by decide +kernel) pr_358
private lemma pr_400 : Nat.Prime 16956786556649257926827164477351227372195233694735049 := checkECPP_sound (A := 0) (B := 13) (k := 49) (q := 346056868503046080139329881994680424866640260556961) (Px := 2802653602675722642166576941237343014064072421991895) (Py := 3256393024309906818794595225778234200607719436079816) (by decide +kernel) pr_390
private lemma pr_401 : Nat.Prime 47560089329155019728111938659482051452711081466287653 := checkECPP_sound (A := 3) (B := 0) (k := 178) (q := 267191513085140560270291790093055919306331433472901) (Px := 26118941578504278335094085055767522449982376461369957) (Py := 20596312632034537882622485041321417981058008974081456) (by decide +kernel) pr_388
private lemma pr_402 : Nat.Prime 364630157119935067816296560766838384029138515331036613 := checkECPP_sound (A := 4) (B := 0) (k := 79048) (q := 4612768914076701090682832703741927406803204738101) (Px := 3801617012392931052487209837751461944661573748604496) (Py := 270280379547995784739135191401787932745549887738662569) (by decide +kernel) pr_381
private lemma pr_403 : Nat.Prime 475600893291550197281119387878591386199064358336074637 := checkECPP_sound (A := 5) (B := 0) (k := 10) (q := 47560089329155019728111938659482051452711081466287653) (Px := 83115976266580956565278764846256728311345726537435947) (Py := 448144365099318972359899776977216992699601661238506906) (by decide +kernel) pr_401
private lemma pr_404 : Nat.Prime 545156952821261164537377296630482171910864197825037983 := checkECPP_sound (A := 0) (B := 1) (k := 2843074259004) (q := 191749107887264005546268160820290636637849) (Px := 393274657299059734287084276634050091003929309229147464) (Py := 226534488422727760541136598370459569465328182864159288) (by decide +kernel) pr_348
private lemma pr_405 : Nat.Prime 858418887996277055442777701647870522064032751088731309 := checkECPP_sound (A := 1) (B := 0) (k := 8228) (q := 104328984929056521079579205521013581246423123841797) (Px := 159731968610752682015784141840863904675917199649900) (Py := 602071649188363521516378076864607612559774449653790975) (by decide +kernel) pr_387
private lemma pr_406 : Nat.Prime 952980566210961041306064591430697950708218017042629657 := checkECPP_sound (A := 423147884065195412052736579529132518107537141643592403) (B := 282098589376796941368491053019421678738358094429061602) (k := 84) (q := 11345006740606679063167435608090571532880136081386299) (Px := 447434727431671037309447373892236590239992293356639268) (Py := 539081250611545795741211811420064023165830060373082126) (by decide +kernel) pr_399
private lemma pr_407 : Nat.Prime 1385718637987710256916833614513330793747223801679773561 := checkECPP_sound (A := 15) (B := 0) (k := 829450) (q := 1670647583323540004722205815333642404819359086777) (Px := 420750013605284458742867097547856036274023877689601468) (Py := 66923208281107816318519839476400074200078994453115788) (by decide +kernel) pr_380
private lemma pr_408 : Nat.Prime 1624259152180645015786099993083214349744371567202636753 := checkECPP_sound (A := 1545908988995678836917011681728550948829058653014754435) (B := 1467558825810712658047923370373887547913745738826872117) (k := 23343) (q := 69582279577631196323784431787798857461423784057041) (Px := 149948464093683254843681081229639187546046657981842884) (Py := 409657558004106403085585582014094972958266219082184044) (by decide +kernel) pr_384
private lemma pr_409 : Nat.Prime 1913404653953376075609891386825950599154348768938376153 := checkECPP_sound (A := 0) (B := 15) (k := 8805667) (q := 217292415662933435435372628142760724347502833101) (Px := 900192836441235309658316958394537970487520219792404358) (Py := 764622782465156403656813612832124648745120676781793295) (by decide +kernel) pr_374
private lemma pr_410 : Nat.Prime 2883485335623485868553773303581932650317871697844884349 := checkECPP_sound (A := 2312731295686611262920947026084618420001488182482845491) (B := 200156391958662482007489397864225243017445878798909639) (k := 787) (q := 3663894962672790176053079162277145614325584300382087) (Px := 1992114276448256796535743115126050739633007569149872704) (Py := 2262873207640066835714662104679031125238635814123832529) (by decide +kernel) pr_396
private lemma pr_411 : Nat.Prime 3318439927889164399042699766113632682034427725245804291 := checkECPP_sound (A := 0) (B := 5) (k := 3120269251575) (q := 1063510761519742230465882313359524196276001) (Px := 1623494989464994819149139660749214421497119741225021247) (Py := 1992235496744756531816442538007667340670834441166376223) (by decide +kernel) pr_350
private lemma pr_412 : Nat.Prime 11533941342493943474215093207587750300910704012056187481 := checkECPP_sound (A := 4355509211480410735278762533357685998497209997841037173) (B := 10592967035982902806329237160630290866271942673264816436) (k := 4) (q := 2883485335623485868553773303581932650317871697844884349) (Px := 4812558173188212050430035029070874157316738955567132997) (Py := 3404274806726224850943061922058787246110445543771375478) (by decide +kernel) pr_410
private lemma pr_413 : Nat.Prime 123750628290426284349984646335119453023766172906283673441 := checkECPP_sound (A := 3) (B := 0) (k := 7298) (q := 16956786556649257926827164477351227372195233694735049) (Px := 18451788805918890873269094167919806423294314355909779371) (Py := 21023141106951245613453976930650549668973057447542908583) (by decide +kernel) pr_400
private lemma pr_414 : Nat.Prime 178471775715563524987941602973644275094194063364480077189 := checkECPP_sound (A := 145776987105942327834008002454872473147360983639057423674) (B := 156675249975816060218652535961129740462972010214198308179) (k := 44656) (q := 3996591179585353031797330772056319601972336016683599) (Px := 60983457185310331631647334097317690334229754252368560216) (Py := 2352258263574477427940358950771933591013708073022816086) (by decide +kernel) pr_397
private lemma pr_415 : Nat.Prime 311523234618450890647190021135766191794566506242393488109 := checkECPP_sound (A := 114288681535359458804466525524788058138598968784196889782) (B := 48543830507662314856892026987795346919943122964798023673) (k := 824968) (q := 377618567772872269769481993363031244206711727249953) (Px := 194168195654350850879623303128696907804726634363345586507) (Py := 58637887136041027419181586842656529549203839614731620379) (by decide +kernel) pr_391
private lemma pr_416 : Nat.Prime 3683129217068464120012411560200627062524220867262648961157 := checkECPP_sound (A := 0) (B := 4) (k := 10101) (q := 364630157119935067816296560766838384029138515331036613) (Px := 669821249414632373029877708197479381390716926420213135424) (Py := 3597583175345738189640566111687909228949471010992373017987) (by decide +kernel) pr_402
private lemma pr_417 : Nat.Prime 6573306976669588267741470342903193610076277047863115706729 := checkECPP_sound (A := 3865346290655481375687137718703818624048998977696394615457) (B := 2576897527103654250458091812469212416032665985130929743638) (k := 2301631) (q := 2855934325124048236985629035685506452813495917935439) (Px := 2462849937848797692761642521213393405997914796147434333989) (Py := 2200684219701218929671780625244803935793218798795084753100) (by decide +kernel) pr_395
private lemma pr_418 : Nat.Prime 20778159591362217928180586979455029334874832232282095557451 := checkECPP_sound (A := 0) (B := 1) (k := 53517468) (q := 388250049336456237581729146439686852342226621241091) (Px := 15137750139989102297046563811031562658923339944486691080908) (Py := 15909688090295032252287938764258715067445584538513436965910) (by decide +kernel) pr_392
private lemma pr_419 : Nat.Prime 27405373616820149849934318790988203579377553623100909712581 := checkECPP_sound (A := 0) (B := 10) (k := 23931925) (q := 1145138705591804664686786323762893913803493852959091) (Px := 1475524053403355541483289213868947358388538642933209585408) (Py := 5072071940203770282653522057641454819342133452125208943988) (by decide +kernel) pr_394
private lemma pr_420 : Nat.Prime 27624989334148487762833399102857588399644721568434852256993 := checkECPP_sound (A := 0) (B := 3) (k := 31570653) (q := 875021157596850713313829748886829136162722633993333) (Px := 23196994450516375669432604955828135745534232809346016140164) (Py := 23150545868933795185081215298878630872162327735092109949382) (by decide +kernel) pr_393
private lemma pr_421 : Nat.Prime 28338893878507619116146484010742354742442453595538961270317 := checkECPP_sound (A := 0) (B := 3) (k := 2457) (q := 11533941342493943474215093207587750300910704012056187481) (Px := 17965925239089113440503915997643180571100294323592381956078) (Py := 23338355409204572542540811255430051095407876174870072955865) (by decide +kernel) pr_412
private lemma pr_422 : Nat.Prime 58743080801609864174180921018099566483195886804036690560523 := checkECPP_sound (A := 48486352407677983127895363380018689795653747838252506494392) (B := 25486416009164068054406537161291875405407739248312214952174) (k := 6575454176) (q := 8933691761706509408146610893179884739003535327609) (Px := 46604000531812221452376875957030066209431898683911088738587) (Py := 12609819671084278074137450514990665441909225571656592396257) (by decide +kernel) pr_382
private lemma pr_423 : Nat.Prime 162766259452593934789002741911426751169969290872469497516029 := checkECPP_sound (A := 0) (B := 1) (k := 912) (q := 178471775715563524987941602973644275094194063364480077189) (Px := 96164749876161382204485007558085477650051175082854910179833) (Py := 34892816041369741542848021053628562882533872292837524174605) (by decide +kernel) pr_414
private lemma pr_424 : Nat.Prime 180633963004941160443514551521394094073529980995438807094837 := checkECPP_sound (A := 4) (B := 0) (k := 92522454599895944) (q := 1952325668250746037203060230423607354098369) (Px := 160383609267532359542094777003665159777297276047310033736324) (Py := 176288549942718692170024253156920715954943418897532086627555) (by decide +kernel) pr_354
private lemma pr_425 : Nat.Prime 1081867829970641709882703849648883227739106936794313028702573 := checkECPP_sound (A := 0) (B := 5) (k := 326017) (q := 3318439927889164399042699766113632682034427725245804291) (Px := 317379519294863842089055779072091137520484382327507290020330) (Py := 294481973029113680152179041423604599462658394609101845122377) (by decide +kernel) pr_411
private lemma pr_426 : Nat.Prime 3202295008271360960124552693213886085895997256295902623558481 := checkECPP_sound (A := 2) (B := 0) (k := 6733156) (q := 475600893291550197281119387878591386199064358336074637) (Px := 2929511208186609069085502162829777641468198256478609284079841) (Py := 2099610537794102010827211011029271057072209095551210060982461) (by decide +kernel) pr_403
private lemma pr_427 : Nat.Prime 4309261183970103020414521525436040684707083358301490107575173 := checkECPP_sound (A := 8) (B := 0) (k := 1170) (q := 3683129217068464120012411560200627062524220867262648961157) (Px := 1430940358993135740703652479504015151386835128751903230589566) (Py := 4070662356174140664379195226455645417357289244474575208857534) (by decide +kernel) pr_416
private lemma pr_428 : Nat.Prime 5915976279002629440967323308617738779808873174926031823002489 := checkECPP_sound (A := 5) (B := 0) (k := 900) (q := 6573306976669588267741470342903193610076277047863115706729) (Px := 1028710350945719515310830591280882727687108203254657812367646) (Py := 5405733382381627232650662757121112832949319790355668322632549) (by decide +kernel) pr_417
private lemma pr_429 : Nat.Prime 12144220526055799821681705011206131845691288405168022565354371 := checkECPP_sound (A := 0) (B := 6) (k := 6346917) (q := 1913404653953376075609891386825950599154348768938376153) (Px := 1022767795397576538941713389644918470618057324011982322082961) (Py := 4000563944692691710707173916531677819953735770295896424518812) (by decide +kernel) pr_409
private lemma pr_430 : Nat.Prime 12267914986670090312232925425333388189977075745220744193340703 := checkECPP_sound (A := 11243692028599303551471363933422437413448377399144800800575638) (B := 8853838459767467776361053785630218934881414591634266217457153) (k := 14291292) (q := 858418887996277055442777701647870522064032751088731309) (Px := 407215168646643138710828128131076368387542114877465110174121) (Py := 1790750795794555408747911987602111532449447483741218951581445) (by decide +kernel) pr_405
private lemma pr_431 : Nat.Prime 17747928837007888322901969925844828151530201033215719885770719 := checkECPP_sound (A := 0) (B := 4) (k := 3) (q := 5915976279002629440967323308617738779808873174926031823002489) (Px := 5220307380190429980925084162650316130679395768459246958354930) (Py := 9303290953535724325965724930801560341492453258003942763054735) (by decide +kernel) pr_428
private lemma pr_432 : Nat.Prime 26180758411217574122181677726305098256586254631283873991777309 := checkECPP_sound (A := 0) (B := 3) (k := 57207354524823) (q := 457646724423472675734687495408528546479116757773) (Px := 26162090075365331699793427112988678712745819177651824454116638) (Py := 11809082034229976730785982445536313150063507133926285613652063) (by decide +kernel) pr_377
private lemma pr_433 : Nat.Prime 28214827817300742673042700583820630337853332307118240116270241 := checkECPP_sound (A := 17654892259948417929915607967653844714329278110302056680941025) (B := 2364985567532031062262838450495686363601741304495291081870603) (k := 20361152) (q := 1385718637987710256916833614513330793747223801679773561) (Px := 13114480435593689400176963649460441396982053208832718851652109) (Py := 27761462393283948314664894396314686523677926478089961007077396) (by decide +kernel) pr_407
private lemma pr_434 : Nat.Prime 73206221735493492571508507622560110506094594102701228586172021 := checkECPP_sound (A := 8) (B := 0) (k := 2650) (q := 27624989334148487762833399102857588399644721568434852256993) (Px := 54588234516307546324274832122074512431255878386461197538389299) (Py := 47291218071951680313955415217099289132500809140128363358921395) (by decide +kernel) pr_420
private lemma pr_435 : Nat.Prime 77099586276500854512627332865659895383430527066090805962195249 := checkECPP_sound (A := 2) (B := 0) (k := 47467540) (q := 1624259152180645015786099993083214349744371567202636753) (Px := 18981652068301194167614574035385208519150945182536283620088753) (Py := 69637749101457123646125416837345218556779572241967595670985095) (by decide +kernel) pr_408
private lemma pr_436 : Nat.Prime 237769485776063405384686489251861754023357484505722056760598149 := checkECPP_sound (A := 0) (B := 1) (k := 763248) (q := 311523234618450890647190021135766191794566506242393488109) (Px := 87050404124988721411408288406861628667796422474207447903672192) (Py := 184934455096635986989433741837032196639718914020383633416788847) (by decide +kernel) pr_415
private lemma pr_437 : Nat.Prime 306831082685645872145442727925647309891236350939629635151834207 := checkECPP_sound (A := 0) (B := 5) (k := 14767) (q := 20778159591362217928180586979455029334874832232282095557451) (Px := 86401644575369852648404680551486124786734290607366563949269493) (Py := 123896067539252357154258355150653709993648219637134492138208381) (by decide +kernel) pr_418
private lemma pr_438 : Nat.Prime 349050155901578344653576243560313583362663700936253385967886119 := checkECPP_sound (A := 0) (B := 2) (k := 81) (q := 4309261183970103020414521525436040684707083358301490107575173) (Px := 60438097421612575163783472115441386783283852777710200305756126) (Py := 177673966013145572280275206062821464477102562693506108525726722) (by decide +kernel) pr_427
private lemma pr_439 : Nat.Prime 2467186760848027344404074651701059386583414131697151186782658233 := checkECPP_sound (A := 1) (B := 0) (k := 32) (q := 77099586276500854512627332865659895383430527066090805962195249) (Px := 2172970438346244446063523049725193020428440146809935775081780702) (Py := 688133519813148160537152062893133771515155676608790045415560260) (by decide +kernel) pr_435
private lemma pr_440 : Nat.Prime 39274378583762671634616669174483216355496556241043220873451156373 := checkECPP_sound (A := 24936113386515981990232805825068708797140670629233791030762638965) (B := 3532616063089764115282980825218067079594928339141453729358040519) (k := 128) (q := 306831082685645872145442727925647309891236350939629635151834207) (Px := 33457947303761518728880474642239656091043647213218335905805139080) (Py := 19999518588100724070429811724984077262125757563739972893960833446) (by decide +kernel) pr_437
private lemma pr_441 : Nat.Prime 66668579777201463828833062520019894422268766878824396719866285083 := checkECPP_sound (A := 27211665215184270950544107151028528335619904848499753763210728590) (B := 58505080212646182543669830374711335921582795424274470590903066481) (k := 1134918) (q := 58743080801609864174180921018099566483195886804036690560523) (Px := 41231561520733683091026330152090499069924831771784722572539747921) (Py := 40990492897689880308929136933583031217896487639973633967544275124) (by decide +kernel) pr_422
private lemma pr_442 : Nat.Prime 70561763594126818258235828252507690914963676585560598701342275889 := checkECPP_sound (A := 0) (B := 11) (k := 74043234559) (q := 952980566210961041306064591430697950708218017042629657) (Px := 20836425979315787358093917339742524654299329636131833341537235670) (Py := 51409321900951853377182630335247997801100416576589457250363814080) (by decide +kernel) pr_406
private lemma pr_443 : Nat.Prime 132541791585363257161149814028184269558407595851798348070642910061 := checkECPP_sound (A := 0) (B := 8) (k := 122512) (q := 1081867829970641709882703849648883227739106936794313028702573) (Px := 48417411368363024439853291508880784793386098529727907374469440561) (Py := 126956765133721776540528528907759659403253238445181581162988188228) (by decide +kernel) pr_425
private lemma pr_444 : Nat.Prime 3655333063696661071080562802609669258259969842346212087096906567383 := checkECPP_sound (A := 1326936478647357772005252279812232895620441189370131702655609190893) (B := 2103068673663792205030355787411378349833617407028825164136041649723) (k := 49932) (q := 73206221735493492571508507622560110506094594102701228586172021) (Px := 1838429697598403514119253454489810256754394169514303828065982027566) (Py := 3159141025123343493312778898877944793870821015377327233731189839101) (by decide +kernel) pr_434
private lemma pr_445 : Nat.Prime 7817667485680581701018870562666574166141027311145417660747094181087 := checkECPP_sound (A := 4480300664308169629823680205504820282349828517498543454697165086234) (B := 2986867109538779753215786803669880188233219011665695636464776724156) (k := 637245) (q := 12267914986670090312232925425333388189977075745220744193340703) (Px := 6218404195271815533041429854689285936808388458189552321662421627893) (Py := 14305514500389669182465882288167595772404121836514461392632488599) (by decide +kernel) pr_430
private lemma pr_446 : Nat.Prime 8466909631704585906261798940042526591628133393610698383423018221513 := checkECPP_sound (A := 5) (B := 0) (k := 323402) (q := 26180758411217574122181677726305098256586254631283873991777309) (Px := 5797637998092575666237401629984921303229423485978404250308929647801) (Py := 2672961393609428815118767125185330801147319479956188050499656668316) (by decide +kernel) pr_432
private lemma pr_447 : Nat.Prime 14061171228744912985809023702657164570151158873922318594462842955693 := checkECPP_sound (A := 1140270877239475679092014789295969095671055557401752473221921909360) (B := 6207418245900938567392360953280346984278460367843109495783510197711) (k := 77843452) (q := 180633963004941160443514551521394094073529980995438807094837) (Px := 6910690827451920119531236646227595162026523444881538771780186350881) (Py := 11322472770417744762091663572558024404244281265809806441862477578819) (by decide +kernel) pr_424
private lemma pr_448 : Nat.Prime 38767089574129141219899109684551469509827075688620219742885959893651 := checkECPP_sound (A := 36571948768128004212180749591166868006668387922565730250591293587586) (B := 24381299178752002808120499727444578671112258615043820167060862391724) (k := 1414579860) (q := 27405373616820149849934318790988203579377553623100909712581) (Px := 5107238034276794901524205403639415318949000884857184785189280637354) (Py := 682568079643347938456289000854963949505332242380099246192454002924) (by decide +kernel) pr_419
private lemma pr_449 : Nat.Prime 373486560235597352144278450046976134409253794843368934808323531669151 := checkECPP_sound (A := 307686086498472804172024531512812516072122860499702392883073699532967) (B := 329619577744180986829442504357533722184499838614257906858156976911695) (k := 13237244) (q := 28214827817300742673042700583820630337853332307118240116270241) (Px := 20807785734674153713136314403439104441650776846652093344855240471926) (Py := 314500952943367095431617416755258043696667079201618948631221979371639) (by decide +kernel) pr_433
private lemma pr_450 : Nat.Prime 501123913869162090750296478138653726738924070070344586383785037630917 := checkECPP_sound (A := 1) (B := 0) (k := 3078794804) (q := 162766259452593934789002741911426751169969290872469497516029) (Px := 149302747362806654918596780552041845674848205360234446273542864268869) (Py := 112704753197201607693729864197272251232744104805253408930872257233116) (by decide +kernel) pr_423
private lemma pr_451 : Nat.Prime 1329304812177619987283102433586676674885616942796879646197413860801801 := checkECPP_sound (A := 24807583345261354916279545846435252330624490749869990526222193784555) (B := 115768722277886322942637880616697844209580956832726622455703570994590) (k := 109459871) (q := 12144220526055799821681705011206131845691288405168022565354371) (Px := 293060134082095723887003162885066298833264974402449058521053030289298) (Py := 644192895536064041642446356411286268402562239155334527114514839877920) (by decide +kernel) pr_429
private lemma pr_452 : Nat.Prime 7843217764947544395029847450986498986220659156608259878866807892376753 := checkECPP_sound (A := 0) (B := 4) (k := 21) (q := 373486560235597352144278450046976134409253794843368934808323531669151) (Px := 3677333497088431243702722025006404181958607375815803179198752074413352) (Py := 1783129390469588551101538845386417245491804929985757093384609854303979) (by decide +kernel) pr_449
private lemma pr_453 : Nat.Prime 21884479052351909832559329499224089624211368899723371488745920563432861 := checkECPP_sound (A := 14476336220456998254287787674514148232940980872240620604820670785996078) (B := 2356064462854028892005415283268068947223530948252623240298473669519765) (k := 5987) (q := 3655333063696661071080562802609669258259969842346212087096906567383) (Px := 6031316254510282534189204524159361542280166918219590721738160011816289) (Py := 21438958889693882333606785665400275544463964548534029453112746900988930) (by decide +kernel) pr_444
private lemma pr_454 : Nat.Prime 97991377987980522855807756494001106706806128725747329596543002018440573 := checkECPP_sound (A := 0) (B := 5) (k := 412127644) (q := 237769485776063405384686489251861754023357484505722056760598149) (Px := 57257950052326618273051716663042553170347651946324006445531830166868079) (Py := 49879222899643767822168279345115465682058744182171622222323765345912879) (by decide +kernel) pr_436
private lemma pr_455 : Nat.Prime 517099571937094175053126846665217226530504990747986182370793991852051561 := checkECPP_sound (A := 458029140896028309731560515724935420156462408997426679880558623180031793) (B := 132986236618320814803331394928217871260806609082289059130107751502670675) (k := 36775) (q := 14061171228744912985809023702657164570151158873922318594462842955693) (Px := 501755609701490504599767619460514396939424470546767136901643563044442470) (Py := 176945529600063488054381978353304459046093708406701571589241575244327932) (by decide +kernel) pr_447
private lemma pr_456 : Nat.Prime 642951700864568680627818625371547081798560341480516510713314032238236369 := checkECPP_sound (A := 313200438532901790552974674933922286365651439120740970356300223656567402) (B := 626400877065803581105949349867844572731302878241481940712600447313134804) (k := 16370767) (q := 39274378583762671634616669174483216355496556241043220873451156373) (Px := 151498916707161464618118045313678488533078492643088221335303542458784592) (Py := 587963533920209705414096585197687128645940878551936635953173417280820817) (by decide +kernel) pr_440
private lemma pr_457 : Nat.Prime 1166984390679603150663128649799487773716618693995775005441061450520163729 := checkECPP_sound (A := 240806302838648269184455118212592715211365762253096429694187283440668704) (B := 938527129012167613231722512008053659285322970832580956756832489307221622) (k := 473002048) (q := 2467186760848027344404074651701059386583414131697151186782658233) (Px := 180785838871006764133965988871791689736817772576503352308897615996747120) (Py := 753723616099108257182933174784265782312677559961512032350143752773740976) (by decide +kernel) pr_439
private lemma pr_458 : Nat.Prime 2012515921061766108148622481054120439494292818362675167306955773259291047 := checkECPP_sound (A := 0) (B := 10) (k := 51913) (q := 38767089574129141219899109684551469509827075688620219742885959893651) (Px := 1266645531230483950174919227202688659174861924632875107365212076203453641) (Py := 787147897608883751990634920864158666858641108897616997703422431015102027) (by decide +kernel) pr_448
private lemma pr_459 : Nat.Prime 6941067331001764118982356518698492769138306222873702753086440856446384821 := checkECPP_sound (A := 2455553472048628029383253600983625106987078445097171419969005836232095539) (B := 5587760406398758745505123640877664399028873334420796144320821400458255659) (k := 13851) (q := 501123913869162090750296478138653726738924070070344586383785037630917) (Px := 5330807163648037780143286424580989254586989735731248890537559316491380317) (Py := 6902469591484715133756462610778568379816723695680137868650981249864558141) (by decide +kernel) pr_450
private lemma pr_460 : Nat.Prime 13882134662003528237964713037396985544501052645909685110963217049313773801 := checkECPP_sound (A := 11) (B := 0) (k := 2) (q := 6941067331001764118982356518698492769138306222873702753086440856446384821) (Px := 622766474952374108939828818696373507149544254944315399226496889219989568) (Py := 7240885778713917373620079747820027276453666826508307136952682869965350646) (by decide +kernel) pr_459
private lemma pr_461 : Nat.Prime 32200254736988257730377959696865927035376986149773802927148095083630361537 := checkECPP_sound (A := 10984857101068429590180338268217642530547738646645459545882431150155702550) (B := 21969714202136859180360676536435285061095477293290919091764862300311405100) (k := 16) (q := 2012515921061766108148622481054120439494292818362675167306955773259291047) (Px := 13262456363807500600612486059634574431586308430985249053521723059985849590) (Py := 30322033866459669655803851910570971125715973585840926359335778114811556562) (by decide +kernel) pr_458
private lemma pr_462 : Nat.Prime 180467750606045867093541269486160812059146241771047177647407103156366116391 := checkECPP_sound (A := 97903915961269423477237576789392038918596876296272536792938772345787232551) (B := 125425194176194904682672141021648296632113331454530750411094882615980193831) (k := 13) (q := 13882134662003528237964713037396985544501052645909685110963217049313773801) (Px := 127716752681791520145129725750170643061854706260211820283882105382995461039) (Py := 177265930659542689661377372610765858636048558663366725720839013603730696575) (by decide +kernel) pr_460
private lemma pr_463 : Nat.Prime 208316351080120252523413234620381254523759992909836504487236566342334453147 := checkECPP_sound (A := 2318920420186867375028718752731516747945380255026009326388533206037118214) (B := 1545946946791244916685812501821011165296920170017339550925688804024745476) (k := 324) (q := 642951700864568680627818625371547081798560341480516510713314032238236369) (Px := 78391389243359962468147280883344843129133088660649488958451812708604563436) (Py := 101152563687798156508577029529276816097240102317841824305376970513626411992) (by decide +kernel) pr_456
private lemma pr_464 : Nat.Prime 512602729331561406727251417623652918745593717719075365954822797169256929159 := checkECPP_sound (A := 0) (B := 2) (k := 65569779) (q := 7817667485680581701018870562666574166141027311145417660747094181087) (Px := 91413657220171308596009015015003457330773081774343737652891762605173726875) (Py := 357748857799653340749200157830035757149252957565794855111543498079483538715) (by decide +kernel) pr_445
private lemma pr_465 : Nat.Prime 514263373251217529155311683902266882040903459636768038452613157816040268199 := checkECPP_sound (A := 0) (B := 2) (k := 23499) (q := 21884479052351909832559329499224089624211368899723371488745920563432861) (Px := 178050951159734006456968204138177391403857844212811712583106253837502392116) (Py := 133531308220140936946007328442775131196325763088508620844409664816663417632) (by decide +kernel) pr_453
private lemma pr_466 : Nat.Prime 754955438301971467433969115899269244384830626185265973558204957521149192893 := checkECPP_sound (A := 0) (B := 5) (k := 42537664266928) (q := 17747928837007888322901969925844828151530201033215719885770719) (Px := 606096739530847087257073460574383976849410326907258478141619230019556780675) (Py := 738204960380632437016958443827566167381521180363487638922531544455224749422) (by decide +kernel) pr_431
private lemma pr_467 : Nat.Prime 16115867868391951664895405991079529055842577655726139149817061460728276530521 := checkECPP_sound (A := 9373514984676951478561613688689113838602315575269285015709923502668487369789) (B := 6249009989784634319041075792459409225734877050179523343806615668445658246526) (k := 228393779400) (q := 70561763594126818258235828252507690914963676585560598701342275889) (Px := 4934361391904629299814032680553449043888019566849761115847659833770314761189) (Py := 508252867079063497128248802223992979535409143305001076051261594046011957421) (by decide +kernel) pr_442
private lemma pr_468 : Nat.Prime 29251230002489026870028998498943347011851169150833502290455169536774790767273 := checkECPP_sound (A := 1) (B := 0) (k := 220694391200) (q := 132541791585363257161149814028184269558407595851798348070642910061) (Px := 5287768955241450253514693994810151975625127895836438526857881059794187617659) (Py := 21733730790512519798370347101847963456499227609346051488957563711206052369967) (by decide +kernel) pr_443
private lemma pr_469 : Nat.Prime 35913082370603127551614712627746001599770102112438388351834013528116857201073 := checkECPP_sound (A := 19111640325876518170742332451022725997538475393168966900683597842448152077761) (B := 770066093716636263289984091433150131768949557966515149844394052259815651483) (k := 4578871) (q := 7843217764947544395029847450986498986220659156608259878866807892376753) (Px := 879769347488634344731556559603689307505320955182906122289812491831667853234) (Py := 26517397341705477054193551208141308054645313892641925170721339680480235819575) (by decide +kernel) pr_452
private lemma pr_470 : Nat.Prime 44163066428985493534963605739520825959216209365679735454715923302733566112199 := checkECPP_sound (A := 32021497685075544895297381997308061727172839740967362530048434504031163276194) (B := 15520380715325456331246773507837905282720040327745957699818781940577086473031) (k := 212) (q := 208316351080120252523413234620381254523759992909836504487236566342334453147) (Px := 9585783050093548511645180607224710966523005781373656228971720197690107385714) (Py := 35093018043510532385805180269847781004744719465976448207762235459501739193174) (by decide +kernel) pr_463
private lemma pr_471 : Nat.Prime 168536133293396540960798241053396262102920551489173933967161535101832123935733 := checkECPP_sound (A := 2) (B := 0) (k := 5234) (q := 32200254736988257730377959696865927035376986149773802927148095083630361537) (Px := 78240276237729535509664030559931290521691256967775794531259948277771456530123) (Py := 151471947069727258070566690521080660582391411102201382568930865354101724298815) (by decide +kernel) pr_461
private lemma pr_472 : Nat.Prime 193390414420703419978744871892954348670868944941491087582737359788729369244883 := checkECPP_sound (A := 136547644829859503069478314977272571374765550549199771375391328071694471479041) (B := 53136583492677057440141172041060529385774770771272303445363530903106382475466) (k := 12) (q := 16115867868391951664895405991079529055842577655726139149817061460728276530521) (Px := 17889223531206974729010394794605195093293221203561632276451933641589470503125) (Py := 59763663852317639364480413144390874803576326421346928368912157670089872600066) (by decide +kernel) pr_467
private lemma pr_473 : Nat.Prime 1635988434800372169929411074153716452581316693722257658236839315095009498388383 := checkECPP_sound (A := 1477376728912887831271829392297051313159426555433032781960399824308141962317221) (B := 1318765023025403492614247710440386173737536417143807905683960333521274426246059) (k := 2167) (q := 754955438301971467433969115899269244384830626185265973558204957521149192893) (Px := 168329368242882133766817344259319025376318588566677605523340037552641459102328) (Py := 1311984756769459041543840815035814158815989529383400207268530521922114285315779) (by decide +kernel) pr_466
private lemma pr_474 : Nat.Prime 12102708758893253984894158155550402539122524411891736874568062558975380876874707 := checkECPP_sound (A := 5367609643712192532107879330605759465560732704112236530881312589294822548716224) (B := 11191049111247341371108558492657813467121818409446894332697770972051557023913201) (k := 10370926) (q := 1166984390679603150663128649799487773716618693995775005441061450520163729) (Px := 7066831353727349910022153076569585489367732036414246754110024814090175695512470) (Py := 4654170235827723653810283562938624046012311555231423918075872026442370747435622) (by decide +kernel) pr_457
private lemma pr_475 : Nat.Prime 45127125266167589400907755574107821165958076965171458978870899872136868824640389 := checkECPP_sound (A := 0) (B := 6) (k := 87751) (q := 514263373251217529155311683902266882040903459636768038452613157816040268199) (Px := 400963687540817835763852002506520644734588798831526608794160726542930837533379) (Py := 38911660490038438838906190491353028729195305336318877563537563846732264984175441) (by decide +kernel) pr_465
private lemma pr_476 : Nat.Prime 111247213566425307555199953042452718775549585256245010487768637990046047793631253 := checkECPP_sound (A := 97878670713771797312155920880712822900144577586219001241144234932994278006855922) (B := 19257680718603755527674608131831045091309851525380324500423675253946322882176643) (k := 68) (q := 1635988434800372169929411074153716452581316693722257658236839315095009498388383) (Px := 24193581004267031417035742135835615693958555106785552392580900035345987128221944) (Py := 72286930345200541008587729395508551525145965832468353047079670027142539850909244) (by decide +kernel) pr_473
private lemma pr_477 : Nat.Prime 5603554155367576595005995226019836375613728802705874172925012964805601345993203133 := checkECPP_sound (A := 4) (B := 0) (k := 57184155080) (q := 97991377987980522855807756494001106706806128725747329596543002018440573) (Px := 3290236488051359371458193020802061223435144805627391958638875032184858202618328809) (Py := 5042231440891834657310566630850111441758836412022779955991180566582957294239358607) (by decide +kernel) pr_454
private lemma pr_478 : Nat.Prime 9344765939579725834636796055566028377146352271990004033349041106216978726811939559 := checkECPP_sound (A := 0) (B := 1) (k := 84) (q := 111247213566425307555199953042452718775549585256245010487768637990046047793631253) (Px := 4949075180312740331285678393281228892136532775837778154887032103524376327046588641) (Py := 3290533682682475793678111554423121925261152198851153235862489508289096708766715854) (by decide +kernel) pr_476
private lemma pr_479 : Nat.Prime 38954828284904719220704328257993320346133987591873922020042092542986693451736375429 := checkECPP_sound (A := 0) (B := 5) (k := 1331733) (q := 29251230002489026870028998498943347011851169150833502290455169536774790767273) (Px := 28280953022570678478597880814135209209633367729020638671103175656704756293526042498) (Py := 6206001216784098321268926491041579566234237276893120914399277841245442039083223226) (by decide +kernel) pr_468
private lemma pr_480 : Nat.Prime 343243891251863969855039952895926841927789031596068593009620697517241999386310930003 := checkECPP_sound (A := 0) (B := 11) (k := 2036619) (q := 168536133293396540960798241053396262102920551489173933967161535101832123935733) (Px := 13369787597655331004918727564299945742303033018253972955193861717434668388852878512) (Py := 227613584038444942121261950935024616616908493897504224304896403842572042347570030024) (by decide +kernel) pr_471
private lemma pr_481 : Nat.Prime 3233250747647091695318459245413445588729121519161289397777732480692831976638078540477 := checkECPP_sound (A := 940020409021622390442776306457228834333817662459575413657546009278639851494784507721) (B := 626680272681081593628517537638152556222545108306383609105030672852426567663189671814) (k := 83) (q := 38954828284904719220704328257993320346133987591873922020042092542986693451736375429) (Px := 1968742054239297269136330513679918695063814748864300748868549818836039080705008451736) (Py := 521566533014440628735209614388652973655243949577829476277856712684023175634187006287) (by decide +kernel) pr_479
private lemma pr_482 : Nat.Prime 3279783026927669961755655562234077172436162003323580816698381763746218516783089994727 := checkECPP_sound (A := 0) (B := 6) (k := 6398294116) (q := 512602729331561406727251417623652918745593717719075365954822797169256929159) (Px := 2886468846902874588620981258087155848280863073045466432232109328610528329547077056645) (Py := 2163831037037445660335752152628620004794425723706836466135126344347086820186132206361) (by decide +kernel) pr_464
private lemma pr_483 : Nat.Prime 3470907712722013971181419112226928957158497297963424760730594204915897639949344613269 := checkECPP_sound (A := 8) (B := 0) (k := 76914) (q := 45127125266167589400907755574107821165958076965171458978870899872136868824640389) (Px := 2566900185484689128641213460186191114342200409562571622433775667678359407465959664825) (Py := 1676186464440822891348329996046446374260797996405170484138791041634175021260457338683) (by decide +kernel) pr_475
private lemma pr_484 : Nat.Prime 7987755131341561504049682864794769967544863504024311384730382678958034246513043575513 := checkECPP_sound (A := 7449056253324860416180159301030685846896773349385746722580434184029515119652340756474) (B := 6192092204619224544484604318914489565384562988562429177563887695862970490310700845383) (k := 41303780) (q := 193390414420703419978744871892954348670868944941491087582737359788729369244883) (Px := 6062284884709627948446463607475289947274279985697166963598077671810269371608575467020) (Py := 1210088209430771761747602829711512966501411907621480098848905039488087479801444854904) (by decide +kernel) pr_472
private lemma pr_485 : Nat.Prime 139984593774904293002859204912379105089652379434798493002837154060135475344068699424857 := checkECPP_sound (A := 3640028143108187071649217507383007383731970751444517862361045927063455235806448441640) (B := 49088216687040222382052546642381706619038773645895842909186415304754128605227198769379) (k := 14980) (q := 9344765939579725834636796055566028377146352271990004033349041106216978726811939559) (Px := 116539943946671887862522828331206372720042315848855113623689616313952538763389247436510) (Py := 33402303900733888751339951302129855375787480036076069053757054486291245050351554878403) (by decide +kernel) pr_478
private lemma pr_486 : Nat.Prime 624017394295888697196462634364794998624720453198128853771102368773716571491149158349161 := checkECPP_sound (A := 76840711695613809757205554063578642309974418113535734406104734115622756110701341156358) (B := 259232939229038772236957914163984094414889763141733440861103945668320694570850613553959) (k := 1818) (q := 343243891251863969855039952895926841927789031596068593009620697517241999386310930003) (Px := 7495894989617855218532769195599988034766323159575196871482712524163598805089173536691) (Py := 105013977847934674145407424860773538250793290884253083820238259893567096358959000806872) (by decide +kernel) pr_480
private lemma pr_487 : Nat.Prime 849463803974266520094714790618625987660965984795781849634546198610124931424789812607879 := checkECPP_sound (A := 0) (B := 7) (k := 259) (q := 3279783026927669961755655562234077172436162003323580816698381763746218516783089994727) (Px := 746193217646204125816881047620720757904305975817986620337612631638048923393769034940918) (Py := 676710539735424759026153114891266840139234715020640301219121279761945961749061408974148) (by decide +kernel) pr_482
private lemma pr_488 : Nat.Prime 40774262590764792964546309949694047407726367631875771500754777685779635030984772922326077 := checkECPP_sound (A := 0) (B := 1) (k := 48) (q := 849463803974266520094714790618625987660965984795781849634546198610124931424789812607879) (Px := 24883015009023916455981870508782077848379360130707420799562698745781341901253780897063785) (Py := 25367161077096101754173708481812695148878776001160002244999627310298386533653747538984563) (by decide +kernel) pr_487
private lemma pr_489 : Nat.Prime 92978591750087415882272932520354454795083347526521199211894252947283769152181224594046199 := checkECPP_sound (A := 91792040680248784704837380279925798236457518182943751314849994548409862774269330485765279) (B := 92187557703528328430649231026735350422666127964136233947198080681367831566906628521858919) (k := 2105347279261) (q := 44163066428985493534963605739520825959216209365679735454715923302733566112199) (Px := 51989250856841760270759688555983239512403249703807142938268670264756139350410224536933458) (Py := 6731398625194832642289842706057717243329020493633564921922518716097355040386472614490535) (by decide +kernel) pr_470
private lemma pr_490 : Nat.Prime 327004011058176428454679102675317589489427957605896549960382746659012059328424052464288521 := checkECPP_sound (A := 1) (B := 0) (k := 2336) (q := 139984593774904293002859204912379105089652379434798493002837154060135475344068699424857) (Px := 124344105484829139866064006227369323136599690542187115333031158316844537609997831136324451) (Py := 172100015571789145456089065787384233198939453868994554553272104157283410559881820087049079) (by decide +kernel) pr_485
private lemma pr_491 : Nat.Prime 92141784424336629139332476127671264701927597398782508418987204670758215229811593572700765183 := checkECPP_sound (A := 0) (B := 11) (k := 26546884) (q := 3470907712722013971181419112226928957158497297963424760730594204915897639949344613269) (Px := 88962607891712529320329024882622709371729444981717434591426489137048740701743057726638803532) (Py := 79107752495420283464169802176523122590363728863857460624274412063688935818367647018995076947) (by decide +kernel) pr_483
private lemma pr_492 : Nat.Prime 2703007415666979655205703979185117790752996363144836043128120925041959906302790667801545318417 := checkECPP_sound (A := 214524398068807909143309839617866491329602885963875876438739755955711103674824656174725818920) (B := 1044018737268198491164107886140283591137400711690862598668533478984460704550813326716998985419) (k := 66292) (q := 40774262590764792964546309949694047407726367631875771500754777685779635030984772922326077) (Px := 1230524167131952214891921124580466231615918151165580920679259995366442053451606020477738317655) (Py := 938156518511631846211473970890809475386572298931056461422537404588644592670513810513158674558) (by decide +kernel) pr_488
private lemma pr_493 : Nat.Prime 9859170933404019317908574945660825323106252921669728400831630899771129029589840512278981885891 := checkECPP_sound (A := 7243472522500912151932830572322239012894389901634902498570177803913482552351719560041700977374) (B := 9657963363334549535910440763096318683859186535513203331426903738551310069802292746722267969832) (k := 30150) (q := 327004011058176428454679102675317589489427957605896549960382746659012059328424052464288521) (Px := 4912345320548509345503220334674998413507668101486537229954488419623660771202890817507131642998) (Py := 3812514093607239555278517237134841516305333708731889905585258673502654884241409470395571291584) (by decide +kernel) pr_490
private lemma pr_494 : Nat.Prime 422366361137772451916805577731636441454288642029298153997154922649257363946892021975322950347917 := checkECPP_sound (A := 268829986820023148102327388860944064329119660867269701677464445057832123682689930115846257458809) (B := 76862408334849229525232799993501124802633786470160832905182644977604588945658558837579709713134) (k := 52876728717) (q := 7987755131341561504049682864794769967544863504024311384730382678958034246513043575513) (Px := 168272979359117975324032518842466804409496375157069868339535960200123690010021490354880616962936) (Py := 299483932050087065742345849405635029102181214380550206629687697840441885245923777599483614743155) (by decide +kernel) pr_484
private lemma pr_495 : Nat.Prime 1370424759743158685189291917446854719911769156112092247715596695068186935112987831206778482157937 := checkECPP_sound (A := 0) (B := 9) (k := 507) (q := 2703007415666979655205703979185117790752996363144836043128120925041959906302790667801545318417) (Px := 664483575640542689580409570420140176634667236136634971365531149645613677884962906000343424594027) (Py := 1189645293431546658115572468255003314746412093674977846206455229189740364318051692735739995604950) (by decide +kernel) pr_492
private lemma pr_496 : Nat.Prime 319308969020155973649105016765117149739442213374117493717734029950887555881326164671179386342853479 := checkECPP_sound (A := 0) (B := 1) (k := 756) (q := 422366361137772451916805577731636441454288642029298153997154922649257363946892021975322950347917) (Px := 304449822529475563337425168085320682812404937813039859669672819770613390895785858944044001663736426) (Py := 293230102871316120911400191661716091696945982253414728762208500978500325726369525912150538082942799) (by decide +kernel) pr_494

-- 8. Step-by-step evaluation of terms 0 .. terms 52
def L52 : List ℕ := [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139, 233, 131]
private lemma terms_0 : OMA.S_oeis_a364456.terms 0 = [5] := rfl
private lemma terms_1 : OMA.S_oeis_a364456.terms 1 = [5, 2] := by
  rw [OMA.S_oeis_a364456.terms, terms_0]
  have hn : OMA.S_oeis_a364456.next [5] = 2 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5] : List ℕ).prod - 2 = 3 by decide +kernel] using pr_1)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_2 : OMA.S_oeis_a364456.terms 2 = [5, 2, 3] := by
  rw [OMA.S_oeis_a364456.terms, terms_1]
  have hn : OMA.S_oeis_a364456.next [5, 2] = 3 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2] : List ℕ).prod - 3 = 7 by decide +kernel] using pr_3)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_3 : OMA.S_oeis_a364456.terms 3 = [5, 2, 3, 7] := by
  rw [OMA.S_oeis_a364456.terms, terms_2]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3] = 7 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3] : List ℕ).prod - 7 = 23 by decide +kernel] using pr_8)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_4 : OMA.S_oeis_a364456.terms 4 = [5, 2, 3, 7, 11] := by
  rw [OMA.S_oeis_a364456.terms, terms_3]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7] = 11 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7] : List ℕ).prod - 11 = 199 by decide +kernel] using pr_32)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_5 : OMA.S_oeis_a364456.terms 5 = [5, 2, 3, 7, 11, 13] := by
  rw [OMA.S_oeis_a364456.terms, terms_4]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11] = 13 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11] : List ℕ).prod - 13 = 2297 by decide +kernel] using pr_74)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_6 : OMA.S_oeis_a364456.terms 6 = [5, 2, 3, 7, 11, 13, 17] := by
  rw [OMA.S_oeis_a364456.terms, terms_5]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13] = 17 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13] : List ℕ).prod - 17 = 30013 by decide +kernel] using pr_106)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_7 : OMA.S_oeis_a364456.terms 7 = [5, 2, 3, 7, 11, 13, 17, 29] := by
  rw [OMA.S_oeis_a364456.terms, terms_6]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17] = 29 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17] : List ℕ).prod - 29 = 510481 by decide +kernel] using pr_128)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_8 : OMA.S_oeis_a364456.terms 8 = [5, 2, 3, 7, 11, 13, 17, 29, 23] := by
  rw [OMA.S_oeis_a364456.terms, terms_7]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29] = 23 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29] : List ℕ).prod - 23 = 14804767 by decide +kernel] using pr_144)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_9 : OMA.S_oeis_a364456.terms 9 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31] := by
  rw [OMA.S_oeis_a364456.terms, terms_8]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23] = 31 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23] : List ℕ).prod - 31 = 340510139 by decide +kernel] using pr_159)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_10 : OMA.S_oeis_a364456.terms 10 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37] := by
  rw [OMA.S_oeis_a364456.terms, terms_9]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31] = 37 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31] : List ℕ).prod - 37 = 10555815233 by decide +kernel] using pr_172)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_11 : OMA.S_oeis_a364456.terms 11 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73] := by
  rw [OMA.S_oeis_a364456.terms, terms_10]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37] = 73 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37] : List ℕ).prod - 73 = 390565164917 by decide +kernel] using pr_183)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_12 : OMA.S_oeis_a364456.terms 12 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41] := by
  rw [OMA.S_oeis_a364456.terms, terms_11]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73] = 41 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73] : List ℕ).prod - 41 = 28511257044229 by decide +kernel] using pr_195)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_13 : OMA.S_oeis_a364456.terms 13 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19] := by
  rw [OMA.S_oeis_a364456.terms, terms_12]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41] = 19 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41] : List ℕ).prod - 19 = 1168961538815051 by decide +kernel] using pr_203)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_14 : OMA.S_oeis_a364456.terms 14 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59] := by
  rw [OMA.S_oeis_a364456.terms, terms_13]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19] = 59 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19] : List ℕ).prod - 59 = 22210269237486271 by decide +kernel] using pr_208)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_15 : OMA.S_oeis_a364456.terms 15 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89] := by
  rw [OMA.S_oeis_a364456.terms, terms_14]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59] = 89 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59] : List ℕ).prod - 89 = 1310405885011693381 by decide +kernel] using pr_214)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_16 : OMA.S_oeis_a364456.terms 16 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83] := by
  rw [OMA.S_oeis_a364456.terms, terms_15]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89] = 83 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89] : List ℕ).prod - 83 = 116626123766040718747 by decide +kernel] using pr_229)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_17 : OMA.S_oeis_a364456.terms 17 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43] := by
  rw [OMA.S_oeis_a364456.terms, terms_16]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83] = 43 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83] : List ℕ).prod - 43 = 9679968272581379662847 by decide +kernel] using pr_241)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_18 : OMA.S_oeis_a364456.terms 18 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47] := by
  rw [OMA.S_oeis_a364456.terms, terms_17]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43] = 47 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43] : List ℕ).prod - 47 = 416238635720999325504223 by decide +kernel] using pr_253)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_19 : OMA.S_oeis_a364456.terms 19 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71] := by
  rw [OMA.S_oeis_a364456.terms, terms_18]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47] = 71 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47] : List ℕ).prod - 71 = 19563215878886968298700619 by decide +kernel] using pr_264)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_20 : OMA.S_oeis_a364456.terms 20 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79] := by
  rw [OMA.S_oeis_a364456.terms, terms_19]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71] = 79 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71] : List ℕ).prod - 79 = 1388988327400974749207748911 by decide +kernel] using pr_270)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_21 : OMA.S_oeis_a364456.terms 21 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151] := by
  rw [OMA.S_oeis_a364456.terms, terms_20]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79] = 151 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79] : List ℕ).prod - 151 = 109730077864677005187412170059 by decide +kernel] using pr_284)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_22 : OMA.S_oeis_a364456.terms 22 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137] := by
  rw [OMA.S_oeis_a364456.terms, terms_21]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151] = 137 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151] : List ℕ).prod - 137 = 16569241757566227783299237701573 by decide +kernel] using pr_291)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_23 : OMA.S_oeis_a364456.terms 23 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67] := by
  rw [OMA.S_oeis_a364456.terms, terms_22]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137] = 67 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137] : List ℕ).prod - 67 = 2269986120786573206311995565134203 by decide +kernel] using pr_303)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_24 : OMA.S_oeis_a364456.terms 24 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181] := by
  rw [OMA.S_oeis_a364456.terms, terms_23]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67] = 181 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67] : List ℕ).prod - 181 = 152089070092700404822903702863995909 by decide +kernel] using pr_313)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_25 : OMA.S_oeis_a364456.terms 25 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163] := by
  rw [OMA.S_oeis_a364456.terms, terms_24]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181] = 163 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181] : List ℕ).prod - 163 = 27528121686778773272945570218383292127 by decide +kernel] using pr_329)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_26 : OMA.S_oeis_a364456.terms 26 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167] := by
  rw [OMA.S_oeis_a364456.terms, terms_25]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163] = 167 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163] : List ℕ).prod - 167 = 4487083834944940043490127945596476643103 by decide +kernel] using pr_335)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_27 : OMA.S_oeis_a364456.terms 27 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101] := by
  rw [OMA.S_oeis_a364456.terms, terms_26]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167] = 101 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167] : List ℕ).prod - 101 = 749343000435804987262851366914611599425989 by decide +kernel] using pr_349)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_28 : OMA.S_oeis_a364456.terms 28 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103] := by
  rw [OMA.S_oeis_a364456.terms, terms_27]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101] = 103 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101] : List ℕ).prod - 103 = 75683643044016303713547988058375771542034987 by decide +kernel] using pr_361)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_29 : OMA.S_oeis_a364456.terms 29 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97] := by
  rw [OMA.S_oeis_a364456.terms, terms_28]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103] = 97 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103] : List ℕ).prod - 97 = 7795415233533679282495442770012704468829614173 by decide +kernel] using pr_370)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_30 : OMA.S_oeis_a364456.terms 30 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53] := by
  rw [OMA.S_oeis_a364456.terms, terms_29]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97] = 53 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97] : List ℕ).prod - 53 = 756155277652766890402057948691232333476472584137 by decide +kernel] using pr_378)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_31 : OMA.S_oeis_a364456.terms 31 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223] := by
  rw [OMA.S_oeis_a364456.terms, terms_30]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53] = 223 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53] : List ℕ).prod - 223 = 40076229715596645191309071280635313674253046961847 by decide +kernel] using pr_383)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_32 : OMA.S_oeis_a364456.terms 32 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61] := by
  rw [OMA.S_oeis_a364456.terms, terms_31]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223] = 61 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223] : List ℕ).prod - 61 = 8936999226578051877661922895581674949358429472541549 by decide +kernel] using pr_398)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_33 : OMA.S_oeis_a364456.terms 33 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227] := by
  rw [OMA.S_oeis_a364456.terms, terms_32]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61] = 227 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61] : List ℕ).prod - 227 = 545156952821261164537377296630482171910864197825037983 by decide +kernel] using pr_404)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_34 : OMA.S_oeis_a364456.terms 34 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229] := by
  rw [OMA.S_oeis_a364456.terms, terms_33]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227] = 229 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227] : List ℕ).prod - 229 = 123750628290426284349984646335119453023766172906283673441 by decide +kernel] using pr_413)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_35 : OMA.S_oeis_a364456.terms 35 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113] := by
  rw [OMA.S_oeis_a364456.terms, terms_34]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229] = 113 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229] : List ℕ).prod - 113 = 28338893878507619116146484010742354742442453595538961270317 by decide +kernel] using pr_421)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_36 : OMA.S_oeis_a364456.terms 36 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109] := by
  rw [OMA.S_oeis_a364456.terms, terms_35]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113] = 109 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113] : List ℕ).prod - 109 = 3202295008271360960124552693213886085895997256295902623558481 by decide +kernel] using pr_426)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_37 : OMA.S_oeis_a364456.terms 37 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191] := by
  rw [OMA.S_oeis_a364456.terms, terms_36]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109] = 191 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109] : List ℕ).prod - 191 = 349050155901578344653576243560313583362663700936253385967886119 by decide +kernel] using pr_438)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_38 : OMA.S_oeis_a364456.terms 38 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127] := by
  rw [OMA.S_oeis_a364456.terms, terms_37]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191] = 127 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191] : List ℕ).prod - 127 = 66668579777201463828833062520019894422268766878824396719866285083 by decide +kernel] using pr_441)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_39 : OMA.S_oeis_a364456.terms 39 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157] := by
  rw [OMA.S_oeis_a364456.terms, terms_38]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127] = 157 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127] : List ℕ).prod - 157 = 8466909631704585906261798940042526591628133393610698383423018221513 by decide +kernel] using pr_446)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_40 : OMA.S_oeis_a364456.terms 40 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389] := by
  rw [OMA.S_oeis_a364456.terms, terms_39]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157] = 389 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157] : List ℕ).prod - 389 = 1329304812177619987283102433586676674885616942796879646197413860801801 by decide +kernel] using pr_451)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_41 : OMA.S_oeis_a364456.terms 41 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349] := by
  rw [OMA.S_oeis_a364456.terms, terms_40]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389] = 349 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389] : List ℕ).prod - 349 = 517099571937094175053126846665217226530504990747986182370793991852051561 by decide +kernel] using pr_455)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_42 : OMA.S_oeis_a364456.terms 42 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199] := by
  rw [OMA.S_oeis_a364456.terms, terms_41]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349] = 199 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349] : List ℕ).prod - 199 = 180467750606045867093541269486160812059146241771047177647407103156366116391 by decide +kernel] using pr_462)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_43 : OMA.S_oeis_a364456.terms 43 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337] := by
  rw [OMA.S_oeis_a364456.terms, terms_42]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199] = 337 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199] : List ℕ).prod - 337 = 35913082370603127551614712627746001599770102112438388351834013528116857201073 by decide +kernel] using pr_469)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_44 : OMA.S_oeis_a364456.terms 44 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463] := by
  rw [OMA.S_oeis_a364456.terms, terms_43]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337] = 463 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337] : List ℕ).prod - 463 = 12102708758893253984894158155550402539122524411891736874568062558975380876874707 by decide +kernel] using pr_474)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_45 : OMA.S_oeis_a364456.terms 45 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577] := by
  rw [OMA.S_oeis_a364456.terms, terms_44]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463] = 577 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463] : List ℕ).prod - 577 = 5603554155367576595005995226019836375613728802705874172925012964805601345993203133 by decide +kernel] using pr_477)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_46 : OMA.S_oeis_a364456.terms 46 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193] := by
  rw [OMA.S_oeis_a364456.terms, terms_45]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577] = 193 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577] : List ℕ).prod - 193 = 3233250747647091695318459245413445588729121519161289397777732480692831976638078540477 by decide +kernel] using pr_481)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_47 : OMA.S_oeis_a364456.terms 47 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149] := by
  rw [OMA.S_oeis_a364456.terms, terms_46]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193] = 149 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193] : List ℕ).prod - 149 = 624017394295888697196462634364794998624720453198128853771102368773716571491149158349161 by decide +kernel] using pr_486)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_48 : OMA.S_oeis_a364456.terms 48 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991] := by
  rw [OMA.S_oeis_a364456.terms, terms_47]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149] = 991 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149] : List ℕ).prod - 991 = 92978591750087415882272932520354454795083347526521199211894252947283769152181224594046199 by decide +kernel] using pr_489)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_49 : OMA.S_oeis_a364456.terms 49 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107] := by
  rw [OMA.S_oeis_a364456.terms, terms_48]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991] = 107 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991] : List ℕ).prod - 107 = 92141784424336629139332476127671264701927597398782508418987204670758215229811593572700765183 by decide +kernel] using pr_491)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_50 : OMA.S_oeis_a364456.terms 50 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139] := by
  rw [OMA.S_oeis_a364456.terms, terms_49]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107] = 139 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107] : List ℕ).prod - 139 = 9859170933404019317908574945660825323106252921669728400831630899771129029589840512278981885891 by decide +kernel] using pr_493)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_51 : OMA.S_oeis_a364456.terms 51 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139, 233] := by
  rw [OMA.S_oeis_a364456.terms, terms_50]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139] = 233 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139] : List ℕ).prod - 233 = 1370424759743158685189291917446854719911769156112092247715596695068186935112987831206778482157937 by decide +kernel] using pr_495)
      (by decide +kernel)
  rw [hn]; rfl
private lemma terms_52 : OMA.S_oeis_a364456.terms 52 = [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139, 233, 131] := by
  rw [OMA.S_oeis_a364456.terms, terms_51]
  have hn : OMA.S_oeis_a364456.next [5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139, 233] = 131 :=
    next_eq_of_cert (isPrimeBase_sound (by decide +kernel)) (by decide +kernel)
      (by simpa only [show ([5, 2, 3, 7, 11, 13, 17, 29, 23, 31, 37, 73, 41, 19, 59, 89, 83, 43, 47, 71, 79, 151, 137, 67, 181, 163, 167, 101, 103, 97, 53, 223, 61, 227, 229, 113, 109, 191, 127, 157, 389, 349, 199, 337, 463, 577, 193, 149, 991, 107, 139, 233] : List ℕ).prod - 131 = 319308969020155973649105016765117149739442213374117493717734029950887555881326164671179386342853479 by decide +kernel] using pr_496)
      (by decide +kernel)
  rw [hn]; rfl

private lemma terms_52_eq : OMA.S_oeis_a364456.terms 52 = L52 := terms_52

private lemma a_eq_L52 {i : ℕ} (hi : i < L52.length) :
    OMA.S_oeis_a364456.a (i + 1) = L52[i] := by
  unfold OMA.S_oeis_a364456.a
  simp only [Nat.add_sub_cancel]
  have h52 : i < (OMA.S_oeis_a364456.terms 52).length := by rw [terms_52_eq]; exact hi
  have hlen_le : ∀ k : ℕ, (OMA.S_oeis_a364456.terms k).length = k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [OMA.S_oeis_a364456.terms, List.length_append, List.length_singleton, ih]
  by_cases hle : i + 1 ≤ 52
  · have hlen_i : i < (OMA.S_oeis_a364456.terms (i + 1)).length := by rw [hlen_le]; omega
    have hpre := terms_prefix_getD hlen_i 52 hle
    rw [← hpre, terms_52_eq, List.getD_eq_getElem _ _ hi]
  · have hi52 : i = 52 := by
      have : L52.length = 53 := by decide
      omega
    subst hi52
    have hpre := terms_prefix_getD h52 53 (by decide)
    rw [hpre, terms_52_eq, List.getD_eq_getElem _ _ hi]

private lemma all_primes_le_150_in_L52 :
    (List.range 151).all (fun p => checkComp p || decide (p ∈ L52)) = true := by decide +kernel

end A364456Cert

theorem OMA.solution : OMA.R_oeis_a364456_R1_H1_R1_H1_R1.H1 := by
  intro p hp150 hpp
  have hmem_range : p ∈ List.range 151 := List.mem_range.mpr (by omega)
  have hall := A364456Cert.all_primes_le_150_in_L52
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall p hmem_range with hcomp | hin
  · exact (A364456Cert.checkComp_sound hcomp hpp).elim
  · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hin
    refine ⟨i + 1, by omega, ?_⟩
    rw [A364456Cert.a_eq_L52 hi, hget]
