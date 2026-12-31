import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R2_H2_R1

namespace AgrawalR1H4R2H2R1H1

open Polynomial

private def sumMod9 {R : Type*} [CommRing R] (P : Polynomial R) (r : Fin 9) : R :=
  P.sum (fun k a => if k % 9 = r.val then a else 0)

private lemma sumMod9_add {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 9) :
    sumMod9 (P + Q) r = sumMod9 P r + sumMod9 Q r := by
  unfold sumMod9
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

private lemma sumMod9_sub {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 9) :
    sumMod9 (P - Q) r = sumMod9 P r - sumMod9 Q r := by
  have h : sumMod9 (P - Q) r + sumMod9 Q r = sumMod9 P r := by
    rw [← sumMod9_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma sumMod9_monomial {R : Type*} [CommRing R] (k : ℕ) (a : R) (r : Fin 9) :
    sumMod9 (monomial k a) r = if k % 9 = r.val then a else 0 := by
  unfold sumMod9
  apply Polynomial.sum_monomial_index
  simp

private lemma sumMod9_X_pow_nine_sub_one_mul {R : Type*} [CommRing R]
    (Q : Polynomial R) (r : Fin 9) :
    sumMod9 ((X ^ 9 - 1) * Q) r = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [mul_add, sumMod9_add, ih₁, ih₂, add_zero]
  | monomial k a =>
    have hmul : (X ^ 9 - 1) * monomial k a = monomial (k + 9) a - monomial k a := by
      rw [sub_mul, one_mul, X_pow_mul_monomial, add_comm]
    rw [hmul, sumMod9_sub, sumMod9_monomial, sumMod9_monomial]
    have hmod : (k + 9) % 9 = k % 9 := by omega
    rw [hmod, sub_self]

private lemma sumMod9_mul_X_sub_one {R : Type*} [CommRing R]
    (P : Polynomial R) (r : Fin 9) :
    sumMod9 (P * (X - 1)) r = sumMod9 P ⟨(r.val + 8) % 9, by omega⟩ - sumMod9 P r := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, sumMod9_add, ih₁, ih₂, sumMod9_add, sumMod9_add]
    ring
  | monomial k a =>
    have hmul : monomial k a * (X - 1) = monomial (k + 1) a - monomial k a := by
      rw [mul_sub, mul_one, monomial_mul_X]
    rw [hmul, sumMod9_sub, sumMod9_monomial, sumMod9_monomial, sumMod9_monomial]
    have hiff : (k + 1) % 9 = r.val ↔ k % 9 = (r.val + 8) % 9 := by omega
    simp only [hiff]

private def step9 (m : ℕ) (v : List ℕ) : List ℕ :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  let a5 := v.getD 5 0
  let a6 := v.getD 6 0
  let a7 := v.getD 7 0
  let a8 := v.getD 8 0
  [(a8 + m - a0) % m, (a0 + m - a1) % m, (a1 + m - a2) % m,
   (a2 + m - a3) % m, (a3 + m - a4) % m, (a4 + m - a5) % m,
   (a5 + m - a6) % m, (a6 + m - a7) % m, (a7 + m - a8) % m]

private def powXSubOne9 (m : ℕ) : ℕ → List ℕ
  | 0 => [1 % m, 0, 0, 0, 0, 0, 0, 0, 0]
  | n + 1 => step9 m (powXSubOne9 m n)

private lemma powXSubOne9_lt (m n : ℕ) (hm : 0 < m) :
    ∀ i < 9, (powXSubOne9 m n).getD i 0 < m := by
  induction n with
  | zero =>
    intro i hi
    dsimp only [powXSubOne9]
    interval_cases i
    · exact Nat.mod_lt 1 hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
  | succ n _ =>
    intro i hi
    change (step9 m (powXSubOne9 m n)).getD i 0 < m
    unfold step9
    interval_cases i <;> exact Nat.mod_lt _ hm

private lemma cast_sub_mod (m a b : ℕ) (hb : b < m) :
    (((a + m - b) % m : ℕ) : ZMod m) = (a : ZMod m) - (b : ZMod m) := by
  have h1 : (((a + m - b) % m : ℕ) : ZMod m) = ((a + m - b : ℕ) : ZMod m) :=
    ZMod.natCast_mod (a + m - b) m
  rw [h1]
  have hle : b ≤ a + m := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma sumMod9_pow_eq (m n : ℕ) (hm : 0 < m) (r : Fin 9) :
    sumMod9 (((X : Polynomial (ZMod m)) - 1) ^ n) r =
      (((powXSubOne9 m n).getD r.val 0 : ℕ) : ZMod m) := by
  induction n generalizing r with
  | zero =>
    have h1 : ((X : Polynomial (ZMod m)) - 1) ^ 0 = monomial 0 1 := by
      rw [pow_zero, monomial_zero_left, map_one]
    rw [h1, sumMod9_monomial]
    fin_cases r <;> simp [powXSubOne9, ZMod.natCast_mod]
  | succ n ih =>
    rw [pow_succ, sumMod9_mul_X_sub_one, ih, ih]
    have hlt := powXSubOne9_lt m n hm
    change _ = (((step9 m (powXSubOne9 m n)).getD r.val 0 : ℕ) : ZMod m)
    unfold step9
    fin_cases r
    · exact (cast_sub_mod m _ _ (hlt 0 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 1 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 2 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 3 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 4 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 5 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 6 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 7 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 8 (by omega))).symm

private lemma refute_mod9 (n : ℕ) (hn1 : 1 < n) (hn9 : n % 9 ≠ 0)
    (hne : (powXSubOne9 n n).getD 0 0 ≠ n - 1)
    (hdvd : ((X : Polynomial (ZMod n)) ^ 9 - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) : False := by
  obtain ⟨Q, hQ⟩ := hdvd
  have h0 : sumMod9 (((X : Polynomial (ZMod n)) - 1) ^ n - (X ^ n - 1)) ⟨0, by omega⟩ = 0 := by
    rw [hQ]; exact sumMod9_X_pow_nine_sub_one_mul Q ⟨0, by omega⟩
  rw [sumMod9_sub] at h0
  have hsum : sumMod9 (((X : Polynomial (ZMod n)) - 1) ^ n) ⟨0, by omega⟩ =
      sumMod9 ((X : Polynomial (ZMod n)) ^ n - 1) ⟨0, by omega⟩ := sub_eq_zero.mp h0
  rw [sumMod9_pow_eq n n (by omega) ⟨0, by omega⟩] at hsum
  have hrhs : sumMod9 ((X : Polynomial (ZMod n)) ^ n - 1) ⟨0, by omega⟩ =
      ((n - 1 : ℕ) : ZMod n) := by
    have hX : (X : Polynomial (ZMod n)) ^ n = monomial n 1 := Polynomial.X_pow_eq_monomial n
    have h1 : (1 : Polynomial (ZMod n)) = monomial 0 1 := by
      rw [monomial_zero_left, map_one]
    rw [sumMod9_sub, hX, h1, sumMod9_monomial, sumMod9_monomial]
    simp only [hn9, Nat.zero_mod, ↓reduceIte, zero_sub]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hrhs] at hsum
  have hval := congrArg ZMod.val hsum
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt (powXSubOne9_lt n n (by omega) 0 (by omega)),
      ZMod.val_natCast_of_lt (by omega)] at hval
  exact hne hval

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) f

private def isPrimeNat (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_of_prime {n d f : ℕ} (hp : n.Prime) (hd : 2 ≤ d) :
    noDivFrom n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases h1 : d * d > n
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      · rw [if_neg h2]; exact ih (by omega)

private lemma isPrimeNat_of_prime {n : ℕ} (hp : n.Prime) : isPrimeNat n = true := by
  unfold isPrimeNat
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by omega)⟩

private lemma noDivFrom_sound {n d f : ℕ} (h : noDivFrom n d f = true)
    (hf : d + f > n) : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction f generalizing d with
  | zero => intro k hdk hkk; nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    by_cases h1 : d * d > n
    · intro k hdk hkk; nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        intro k hdk hkk hdvd
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact ih h (by omega) k (by omega) hkk hdvd

private lemma prime_of_isPrimeNat {n : ℕ} (h : isPrimeNat n = true) : n.Prime := by
  unfold isPrimeNat at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmn hdvd => ?_⟩
  by_cases hsq : m * m ≤ n
  · exact noDivFrom_sound h.2 (by omega) m hm2 hsq hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by nlinarith
    have hksq : k * k ≤ n := by nlinarith
    exact noDivFrom_sound h.2 (by omega) k hk2 hksq ⟨m, by linarith⟩

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | f + 1, base, exp, acc =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux m f ((base * base) % m) (exp / 2) acc'

private lemma powModAux_eq (m : ℕ) :
    ∀ f base exp acc, exp < 2 ^ f →
      powModAux m f base exp acc = (acc * base ^ exp) % m := by
  intro f
  induction f with
  | zero =>
    intro base exp acc hexp
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0; simp [powModAux]
  | succ f ih =>
    intro base exp acc hexp
    unfold powModAux
    by_cases he0 : exp = 0
    · subst he0; simp
    · have hne : (exp == 0) ≠ true := by simp [he0]
      rw [if_neg hne]
      have hdiv : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((base * base) % m) (exp / 2) _ hdiv]
      have hbm : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      by_cases hodd : exp % 2 = 1
      · have hob : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [if_pos hob]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % m) * ((base * base) % m) ^ (exp / 2)) % m
            = (((acc * base) % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ exp) % m := by
                congr 1; rw [← sq, ← pow_mul]; conv_rhs => rw [hexp_eq, pow_succ]
                ring
      · have hob : (exp % 2 == 1) ≠ true := by simp [hodd]
        rw [if_neg hob]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % m) ^ (exp / 2)) % m
            = ((acc % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = (acc * (base * base) ^ (exp / 2)) % m := (Nat.mul_mod _ _ _).symm
          _ = (acc * base ^ exp) % m := by
                congr 1; rw [← sq, ← pow_mul, ← hexp_eq]

private def powMod (a e m : ℕ) : ℕ := powModAux m 10 (a % m) e 1

private lemma powMod_eq {a e m : ℕ} (he : e < 1024) : powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 10 (a % m) e 1 (by omega)]
  simp [Nat.pow_mod]

private def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => n
  | d, f + 1 =>
    if n % d == 0 then d
    else minFacAux n (d + 1) f

private lemma minFacAux_le {n m d f : ℕ} (hd : d ≤ m) (hm : m ≤ n) (hf : d + f > n)
    (hdvd : m ∣ n) : minFacAux n d f ≤ m := by
  induction f generalizing d with
  | zero => omega
  | succ f ih =>
    unfold minFacAux
    split_ifs with h1
    · exact hd
    · rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact absurd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)) h1
      · exact ih (by omega) (by omega)

private def checkK (n mf p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    checkK n mf p k &&
      let kv := k + 1
      let pk := p ^ kv
      let pk1 := p ^ (kv + 1)
      if ((n - 1) % pk == 0) &&
          ((n * n - 1) % pk1 != 0) &&
          Nat.ble ((pk1 + 1) * mf) n then
        (n == 121 && p == 3 && kv == 1) || (n == 286 && p == 3 && kv == 1)
      else true

private lemma checkK_spec {n mf p K k : ℕ} (hchk : checkK n mf p K = true)
    (hkK : k ≤ K) (hk1 : 1 ≤ k)
    (hdvd_sub : p ^ k ∣ n - 1) (hndvd : ¬ p ^ (k + 1) ∣ n ^ 2 - 1)
    (hmf : (p ^ (k + 1) + 1) * mf ≤ n) :
    (n = 121 ∧ p = 3 ∧ k = 1) ∨ (n = 286 ∧ p = 3 ∧ k = 1) := by
  induction K with
  | zero => omega
  | succ j ih =>
    simp only [checkK, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hkK with rfl | hlt
    · have hd1 : ((n - 1) % p ^ (j + 1) == 0) = true := by
        rw [beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hdvd_sub
      have hd2 : ((n * n - 1) % p ^ (j + 1 + 1) != 0) = true := by
        rw [bne_iff_ne]; intro h0; apply hndvd; rw [sq]; exact Nat.dvd_of_mod_eq_zero h0
      have hmf_b : Nat.ble ((p ^ (j + 1 + 1) + 1) * mf) n = true := Nat.ble_eq.mpr hmf
      have hcur := hchk.2
      rw [hd1, hd2, hmf_b] at hcur
      simp at hcur
      rcases hcur with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · left; exact ⟨h1, h2, by omega⟩
      · right; exact ⟨h1, h2, by omega⟩
    · exact ih hchk.1 (by omega)

private def checkP (n mf : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 =>
    checkP n mf p &&
      let pv := p + 1
      if Nat.ble 3 pv && (pv % 2 == 1) && isPrimeNat pv &&
          (Nat.gcd n pv == 1) && (powMod pv (n - 1) n == 1 % n) then
        checkK n mf pv 6
      else true

private lemma checkP_spec {n mf P p k : ℕ} (hn300 : n ≤ 300) (hchk : checkP n mf P = true)
    (hpP : p ≤ P) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hp : p.Prime) (hp_odd : Odd p)
    (hcop : Nat.Coprime n p) (hferm : p ^ (n - 1) ≡ 1 [MOD n])
    (hdvd_sub : p ^ k ∣ n - 1) (hndvd : ¬ p ^ (k + 1) ∣ n ^ 2 - 1)
    (hmf : (p ^ (k + 1) + 1) * mf ≤ n) :
    (n = 121 ∧ p = 3 ∧ k = 1) ∨ (n = 286 ∧ p = 3 ∧ k = 1) := by
  induction P with
  | zero => have := hp.two_le; omega
  | succ j ih =>
    simp only [checkP, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hpP with rfl | hlt
    · have hp3 : 3 ≤ j + 1 := by
        have := hp.two_le
        have := Nat.odd_iff.mp hp_odd
        omega
      have h3b : Nat.ble 3 (j + 1) = true := Nat.ble_eq.mpr hp3
      have hodb : ((j + 1) % 2 == 1) = true := beq_iff_eq.mpr (Nat.odd_iff.mp hp_odd)
      have hpr := isPrimeNat_of_prime hp
      have hgcd : (Nat.gcd n (j + 1) == 1) = true := beq_iff_eq.mpr hcop
      have hfm : (powMod (j + 1) (n - 1) n == 1 % n) = true := by
        rw [powMod_eq (by omega)]; exact beq_iff_eq.mpr hferm
      have hcur := hchk.2
      rw [h3b, hodb, hpr, hgcd, hfm] at hcur
      simp only [and_true, ↓reduceIte] at hcur
      exact checkK_spec hcur hk6 hk1 hdvd_sub hndvd hmf
    · exact ih hchk.1 (by omega)

private def checkAllN : ℕ → Bool
  | 0 => true
  | n + 1 =>
    checkAllN n &&
      let nv := n + 1
      if Nat.ble 2 nv && (!isPrimeNat nv) then
        checkP nv (minFacAux nv 2 nv) 12
      else true

private lemma checkAllN_spec {N n p k : ℕ} (hN300 : N ≤ 300) (hchk : checkAllN N = true)
    (hnN : n ≤ N) (hn1 : 1 < n) (hnp : ¬ n.Prime)
    (hp : p.Prime) (hp_odd : Odd p) (hcop : Nat.Coprime n p)
    (hk1 : 1 ≤ k) (hdvd_sub : p ^ k ∣ n - 1) (hndvd : ¬ p ^ (k + 1) ∣ n ^ 2 - 1)
    (hmf : (p ^ (k + 1) + 1) * n.minFac ≤ n)
    (hferm : p ^ (n - 1) ≡ 1 [MOD n]) :
    (n = 121 ∧ p = 3 ∧ k = 1) ∨ (n = 286 ∧ p = 3 ∧ k = 1) := by
  induction N with
  | zero => omega
  | succ j ih =>
    simp only [checkAllN, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hnN with rfl | hlt
    · have h2b : Nat.ble 2 (j + 1) = true := Nat.ble_eq.mpr (by omega)
      have hnpb : (!isPrimeNat (j + 1)) = true := by
        cases hb : isPrimeNat (j + 1)
        · rfl
        · exact absurd (prime_of_isPrimeNat hb) hnp
      have hcur := hchk.2
      rw [h2b, hnpb] at hcur
      simp only [and_true, ↓reduceIte] at hcur
      have hmf_ge : 2 ≤ (j + 1).minFac := (Nat.minFac_prime (by omega)).two_le
      have hmf_le_n : (j + 1).minFac ≤ j + 1 := Nat.minFac_le (by omega)
      have hmf_aux : minFacAux (j + 1) 2 (j + 1) ≤ (j + 1).minFac :=
        minFacAux_le hmf_ge hmf_le_n (by omega) (Nat.minFac_dvd (j + 1))
      have hmf' : (p ^ (k + 1) + 1) * minFacAux (j + 1) 2 (j + 1) ≤ j + 1 :=
        le_trans (Nat.mul_le_mul_left _ hmf_aux) hmf
      have hpk1_le : p ^ (k + 1) ≤ 149 := by nlinarith
      have hp_le12 : p ≤ 12 := by
        have hsq : p ^ 2 ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        nlinarith
      have hk_le6 : k ≤ 6 := by
        by_contra hgt
        have h28 : 2 ^ 8 ≤ p ^ (k + 1) :=
          le_trans (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_left hp.two_le (k + 1))
        omega
      exact checkP_spec hN300 hcur hp_le12 hk1 hk_le6 hp hp_odd hcop hferm hdvd_sub hndvd hmf'
    · exact ih (by omega) hchk.1 (by omega)

private lemma h_chk_all : checkAllN 300 = true := by decide +kernel

private lemma h_121_ne : (powXSubOne9 121 121).getD 0 0 ≠ 120 := by decide +kernel

private lemma h_286_ne : (powXSubOne9 286 286).getD 0 0 ≠ 285 := by decide +kernel

theorem main : OMA.R_wp_agrawal_s_conjecture_R1_H4_R2_H2_R1.H1 := by
  intro n p k hn300 hn1 hnp hp hcop hpk_cond _ hmf _ _ hferm _ hpoly hp_odd hdvd_sub
  by_contra hndvd
  have hk1 : 1 ≤ k := by rcases hpk_cond with ⟨_, h3⟩ | ⟨_, h1⟩ <;> omega
  have hcases := checkAllN_spec (le_refl 300) h_chk_all hn300 hn1 hnp hp hp_odd hcop hk1
    hdvd_sub hndvd hmf hferm
  have hmf_ne0 : n.minFac ≠ 0 := (Nat.minFac_pos n).ne'
  have hdvd1 : ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ∣
      (X - 1) ^ n - (X ^ n - 1) :=
    dvd_trans (dvd_pow_self _ hmf_ne0) hpoly
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact refute_mod9 121 (by omega) (by decide) h_121_ne hdvd1
  · exact refute_mod9 286 (by omega) (by decide) h_286_ne hdvd1

end AgrawalR1H4R2H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R2_H2_R1.H1 :=
  AgrawalR1H4R2H2R1H1.main
